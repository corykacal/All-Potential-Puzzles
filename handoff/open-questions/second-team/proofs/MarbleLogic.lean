-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Identical balls on private tracks play every puzzle with short rules.

A marble machine has balls. Each ball has its own track with two or three stations. A clash is a pair
of stations of two different balls that may not both be occupied. One ball moves at a time, from a
station to a neighboring one.

**Part 1, clauses. Complete.** Take n switches and m rules. Each rule says that at least one of three
switches is in a named position, and no rule names a switch in both positions. Proved:

* `same_plays`. The machine shows exactly the plays of the rules, with the same switches moved in the
  same order, from every legal state to every legal state, whatever the hidden balls are doing.
* `joined`. Two states with the same switches are joined by at most 7m hidden moves.
* `motion_sound`. Nothing new happens when many balls move at once, as long as a ball on its way
  counts at one of its two stations or at both.
* `two_clashes`, `three_neighbors`, `ball_count`. Every station has at most two clashes, every ball
  clashes with at most three others, and there are n + 4m balls.

**Part 2, whole puzzles. Unfinished.** A position is a picture of n bits. A circuit of g gates accepts
or rejects a pair of pictures. The machine holds two pictures and a flag with a middle station.
Proved: `middle_accepts`, the flag can be in the middle only when the circuit accepts the two
pictures. `calm_play`, while the flag is not in the middle, all claims of the gate balls can be taken
back by hidden moves. `open_up`, the
covered picture can then be unlocked. Not proved: that any new picture can be written and that the
gate balls can then be set, so that every allowed move can be made. So there is no final theorem for
whole puzzles yet.

Nothing here is about balls in space. See marble_logic.md and marble_block.md. Lean 4.12, core only.
-/
namespace MarbleLogic

/-! ## Machines -/

/-- Balls on private tracks. `Place b` holds the stations of ball `b`, `track b` says which of
them are neighbors, and `clash` lists the pairs of stations of different balls that may not both
be occupied. -/
structure Machine where
  Ball : Type
  Place : Ball → Type
  track : (b : Ball) → Place b → Place b → Prop
  clash : (b : Ball) → Place b → (c : Ball) → Place c → Prop

namespace Machine

/-- Every ball stands at a station of its own track. -/
def State (M : Machine) : Type := (b : M.Ball) → M.Place b

def Legal (M : Machine) (σ : M.State) : Prop := ∀ b c, b ≠ c → ¬ M.clash b (σ b) c (σ c)

/-- Ball `b` moves to a neighboring station and all other balls stay. -/
structure Step (M : Machine) (σ τ : M.State) (b : M.Ball) : Prop where
  before : M.Legal σ
  after : M.Legal τ
  rest : ∀ c, c ≠ b → τ c = σ c
  along : M.track b (σ b) (τ b)

/-- What an observer notes when a ball goes from one station to the next. `none` is a hidden
move. -/
def Label (M : Machine) (V : Type) : Type := (b : M.Ball) → M.Place b → M.Place b → Option V

/-- `M.Play S σ w h τ`: a play from `σ` to `τ` with the shown moves `w`, in this order, and with
`h` hidden moves. -/
inductive Play (M : Machine) {V : Type} (S : M.Label V) : M.State → List V → Nat → M.State → Prop
  | rest {σ : M.State} : M.Legal σ → Play M S σ [] 0 σ
  | hidden {σ τ υ : M.State} {b : M.Ball} {w : List V} {h : Nat} : M.Step σ τ b →
      S b (σ b) (τ b) = none → Play M S τ w h υ → Play M S σ w (h + 1) υ
  | shown {σ τ υ : M.State} {b : M.Ball} {v : V} {w : List V} {h : Nat} : M.Step σ τ b →
      S b (σ b) (τ b) = some v → Play M S τ w h υ → Play M S σ (v :: w) h υ

variable {M : Machine} {V : Type} {S : M.Label V}

theorem Play.start {σ τ : M.State} {w : List V} {h : Nat} (p : M.Play S σ w h τ) : M.Legal σ := by
  cases p with
  | rest l => exact l
  | hidden s _ _ => exact s.before
  | shown s _ _ => exact s.before

theorem Play.trans {σ τ υ : M.State} {w u : List V} {h k : Nat} (p : M.Play S σ w h τ)
    (q : M.Play S τ u k υ) : M.Play S σ (w ++ u) (h + k) υ := by
  induction p with
  | rest _ => simpa using q
  | @hidden _ _ _ _ _ h s e _ ih =>
    have := Play.hidden s e (ih q)
    rw [show h + 1 + k = h + k + 1 by omega]; exact this
  | shown s e _ ih => exact Play.shown s e (ih q)

/-- All tracks can be used in both directions and a move back is noted like the move itself. -/
structure Even (M : Machine) {V : Type} (S : M.Label V) : Prop where
  track : ∀ b p q, M.track b p q → M.track b q p
  label : ∀ b p q, S b p q = S b q p

theorem Step.back (e : M.Even S) {σ τ : M.State} {b : M.Ball} (s : M.Step σ τ b) :
    M.Step τ σ b :=
  ⟨s.after, s.before, fun c n => (s.rest c n).symm, e.track _ _ _ s.along⟩

theorem Play.reverse (e : M.Even S) {σ τ : M.State} {w : List V} {h : Nat}
    (p : M.Play S σ w h τ) : M.Play S τ w.reverse h σ := by
  induction p with
  | rest l => exact Play.rest l
  | hidden s n _ ih =>
    have one := Play.hidden (s.back e) ((e.label _ _ _).trans n) (Play.rest s.before)
    simpa using ih.trans one
  | shown s n _ ih =>
    have one := Play.shown (s.back e) ((e.label _ _ _).trans n) (Play.rest s.before)
    simpa using ih.trans one

/-- A row of legal states in which neighbors are equal or one hidden move apart. -/
theorem row (s : Nat → M.State) (t : Nat) (l : ∀ i, i ≤ t → M.Legal (s i))
    (n : ∀ i, i < t → s i = s (i + 1) ∨ ∃ b, (∀ c, c ≠ b → s (i + 1) c = s i c) ∧
      M.track b (s i b) (s (i + 1) b) ∧ S b (s i b) (s (i + 1) b) = none) :
    ∃ h, h ≤ t ∧ M.Play S (s 0) [] h (s t) := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, Play.rest (l 0 (Nat.le_refl _))⟩
  | succ t ih =>
    obtain ⟨h, hh, p⟩ := ih (fun i hi => l i (by omega)) (fun i hi => n i (by omega))
    rcases n t (by omega) with e | ⟨b, r, a, e⟩
    · exact ⟨h, by omega, e ▸ p⟩
    · have one := Play.hidden (S := S) ⟨l t (by omega), l (t + 1) (Nat.le_refl _), r, a⟩ e
        (Play.rest (l (t + 1) (Nat.le_refl _)))
      exact ⟨h + 1, by omega, by simpa using p.trans one⟩

/-! ## Balls on the way, several at once

While a ball is between two stations it is counted at one of them or at both. `Cloud O` says that
`O` is such a count for all balls at one moment and that no two counted stations clash. -/

structure Cloud (M : Machine) (O : (b : M.Ball) → M.Place b → Prop) : Prop where
  somewhere : ∀ b, ∃ p, O b p
  near : ∀ b p q, O b p → O b q → p = q ∨ M.track b p q
  free : ∀ b c p q, b ≠ c → O b p → O c q → ¬ M.clash b p c q

def Picks (M : Machine) (O : (b : M.Ball) → M.Place b → Prop) (σ : M.State) : Prop :=
  ∀ b, O b (σ b)

theorem Cloud.legal {O : (b : M.Ball) → M.Place b → Prop} (c : M.Cloud O) {σ : M.State}
    (p : M.Picks O σ) : M.Legal σ :=
  fun b d n => c.free b d _ _ n (p b) (p d)

open Classical in
/-- The moves that lead from `σ` to `τ` when the balls of the list `L` go one after the other. -/
noncomputable def notes (S : M.Label V) (σ τ : M.State) (L : List M.Ball) : List V :=
  L.filterMap fun b => if σ b = τ b then none else S b (σ b) (τ b)

open Classical in
/-- Two ways to pick one counted station per ball are joined by a play. The balls that differ may
go one at a time in every order. -/
theorem serial {O : (b : M.Ball) → M.Place b → Prop} (c : M.Cloud O) (L : List M.Ball)
    (nd : L.Nodup) : ∀ (σ τ : M.State), M.Picks O σ → M.Picks O τ → (∀ b, ¬ b ∈ L → σ b = τ b) →
    ∃ h, h ≤ L.length ∧ M.Play S σ (notes S σ τ L) h τ := by
  induction L with
  | nil =>
    intro σ τ p _ e
    have : σ = τ := funext fun b => e b (by simp)
    exact ⟨0, by simp, this ▸ Play.rest (c.legal p)⟩
  | cons b L ih =>
    intro σ τ p q e
    obtain ⟨nb, nd⟩ := List.nodup_cons.mp nd
    by_cases same : σ b = τ b
    · obtain ⟨h, hh, r⟩ := ih nd σ τ p q (fun d hd => by
        by_cases x : d = b
        · exact x ▸ same
        · exact e d (by simp [x, hd]))
      refine ⟨h, by simp; omega, ?_⟩
      simpa [notes, same] using r
    · let ρ : M.State := fun d => if d = b then τ d else σ d
      have ρb : ρ b = τ b := by simp [ρ]
      have ρd : ∀ d, d ≠ b → ρ d = σ d := fun d hd => by simp [ρ, hd]
      have pρ : M.Picks O ρ := fun d => by
        by_cases x : d = b
        · subst x; rw [ρb]; exact q d
        · rw [ρd d x]; exact p d
      obtain ⟨h, hh, r⟩ := ih nd ρ τ pρ q (fun d hd => by
        by_cases x : d = b
        · subst x; exact ρb
        · rw [ρd d x]; exact e d (by simp [x, hd]))
      have step : M.Step σ ρ b := ⟨c.legal p, c.legal pρ, ρd, by
        rw [ρb]; exact (c.near b _ _ (p b) (q b)).resolve_left same⟩
      have rest : notes S ρ τ L = notes S σ τ L := by
        unfold notes
        have key : ∀ K : List M.Ball, (∀ d, d ∈ K → d ≠ b) →
            K.filterMap (fun b => if ρ b = τ b then none else S b (ρ b) (τ b)) =
            K.filterMap (fun b => if σ b = τ b then none else S b (σ b) (τ b)) := by
          intro K hK
          induction K with
          | nil => rfl
          | cons d K ihK =>
            have hd := hK d (by simp)
            have t := ihK (fun x hx => hK x (by simp [hx]))
            rw [List.filterMap_cons, List.filterMap_cons, t, ρd d hd]
        exact key L (fun d hd x => nb (x ▸ hd))
      rw [rest] at r
      cases lab : S b (σ b) (τ b) with
      | none =>
        have t : notes S σ τ (b :: L) = notes S σ τ L := by
          unfold notes; rw [List.filterMap_cons]; simp only [same, if_false, lab]
        rw [t]
        exact ⟨h + 1, by simp; omega, Play.hidden step (by rw [ρb]; exact lab) r⟩
      | some v =>
        have t : notes S σ τ (b :: L) = v :: notes S σ τ L := by
          unfold notes; rw [List.filterMap_cons]; simp only [same, if_false, lab]
        rw [t]
        exact ⟨h, by simp; omega, Play.shown step (by rw [ρb]; exact lab) r⟩

/-- A motion of all balls at once, seen at finitely many moments. From one moment to the next
every ball keeps a station at which it is counted. The observer notes for every ball the last
station `σ b` at which it was counted and changes the note only when the ball is no longer counted
there. Changes at the same moment are written down in any order `L`. -/
inductive Motion (M : Machine) {V : Type} (S : M.Label V) (σ₀ : M.State) :
    List V → ((b : M.Ball) → M.Place b → Prop) → M.State → Prop
  | start {O : (b : M.Ball) → M.Place b → Prop} : M.Cloud O → M.Picks O σ₀ →
      Motion M S σ₀ [] O σ₀
  | next {O O' : (b : M.Ball) → M.Place b → Prop} {σ τ : M.State} {w : List V}
      {L : List M.Ball} : Motion M S σ₀ w O σ → M.Cloud O' →
      L.Nodup → (∀ b, ¬ b ∈ L → σ b = τ b) →
      (∀ b, O' b (τ b)) → (∀ b, O' b (σ b) → τ b = σ b) → (∀ b, ¬ O' b (σ b) → O b (τ b)) →
      Motion M S σ₀ (w ++ notes S σ τ L) O' τ

theorem Motion.picks {σ₀ : M.State} {w : List V} {O : (b : M.Ball) → M.Place b → Prop}
    {σ : M.State} (m : M.Motion S σ₀ w O σ) : M.Cloud O ∧ M.Picks O σ := by
  cases m with
  | start c p => exact ⟨c, p⟩
  | next _ c _ _ p _ _ => exact ⟨c, p⟩

/-- **Moving many balls at once brings nothing new.** What the observer notes is a play. -/
theorem Motion.play {σ₀ : M.State} {w : List V} {O : (b : M.Ball) → M.Place b → Prop}
    {σ : M.State} (m : M.Motion S σ₀ w O σ) : ∃ h, M.Play S σ₀ w h σ := by
  induction m with
  | start c p => exact ⟨0, Play.rest (c.legal p)⟩
  | @next O O' σ τ w L m _ nd out _ keep new ih =>
    obtain ⟨h, r⟩ := ih
    obtain ⟨c, pσ⟩ := m.picks
    have pτ : M.Picks O τ := fun b => by
      by_cases x : O' b (σ b)
      · rw [keep b x]; exact pσ b
      · exact new b x
    obtain ⟨k, _, q⟩ := serial (S := S) c L nd σ τ pσ pτ out
    exact ⟨h + k, r.trans q⟩

open Classical in
/-- The observer can always go on. -/
theorem Motion.goes_on {σ₀ : M.State} {w : List V} {O O' : (b : M.Ball) → M.Place b → Prop}
    {σ : M.State} (m : M.Motion S σ₀ w O σ) (c : M.Cloud O')
    (meet : ∀ b, ∃ p, O b p ∧ O' b p) (L : List M.Ball) (nd : L.Nodup) (all : ∀ b, b ∈ L) :
    ∃ τ, M.Motion S σ₀ (w ++ notes S σ τ L) O' τ := by
  let τ : M.State := fun b => if O' b (σ b) then σ b else Classical.choose (meet b)
  have keep : ∀ b, O' b (σ b) → τ b = σ b := fun b x => by simp [τ, x]
  have new : ∀ b, ¬ O' b (σ b) → O b (τ b) ∧ O' b (τ b) := fun b x => by
    simp only [τ, x, if_false]; exact Classical.choose_spec (meet b)
  refine ⟨τ, Motion.next m c nd (fun b n => absurd (all b) n) (fun b => ?_) keep
    (fun b x => (new b x).1)⟩
  by_cases x : O' b (σ b)
  · rw [keep b x]; exact x
  · exact (new b x).2

/-- The stations that may not be occupied together with station `p` of ball `b`. -/
def Against (M : Machine) (b : M.Ball) (p : M.Place b) (c : M.Ball) (q : M.Place c) : Prop :=
  M.clash b p c q ∨ M.clash c q b p

end Machine

/-! ## Lists of numbers -/

/-- The numbers below `n`. -/
def numbers : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (numbers n).map Fin.succ

theorem numbers_length (n : Nat) : (numbers n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [numbers, ih]

theorem numbers_mem {n : Nat} (i : Fin n) : i ∈ numbers n := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => exact List.mem_cons_self _ _
    | succ i =>
      refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i, by omega⟩, ih _, rfl⟩)

theorem numbers_nodup (n : Nat) : (numbers n).Nodup := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    refine List.Pairwise.cons (fun a ha e => ?_) (List.pairwise_map.mpr (ih.imp fun h e => h ?_))
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact absurd (congrArg Fin.val e) (by simp)
    · exact Fin.ext (by have := congrArg Fin.val e; simp at this; omega)

/-! ## Chains of uses

`lit i` is the thing that use `i` needs. The uses of one thing form a chain in the order of their
numbers. -/

section
variable {N : Nat} {L : Type} [DecidableEq L] (lit : Fin N → L)

/-- The last use of `l` before number `t`. -/
def last (l : L) : Nat → Option (Fin N)
  | 0 => none
  | t + 1 => if h : t < N then
      if lit ⟨t, h⟩ = l then some ⟨t, h⟩ else last l t
    else last l t

/-- The use before use `i` of the same thing. -/
def prev (i : Fin N) : Option (Fin N) := last lit (lit i) i.1

variable {lit}

theorem last_some {l : L} {t : Nat} {j : Fin N} (h : last lit l t = some j) :
    j.1 < t ∧ lit j = l ∧ ∀ i : Fin N, j.1 < i.1 → i.1 < t → lit i ≠ l := by
  induction t with
  | zero => simp [last] at h
  | succ t ih =>
    unfold last at h
    split at h
    next ht =>
      split at h
      next e =>
        cases h
        exact ⟨Nat.lt_succ_self t, e, fun i a b => absurd a (by simp; omega)⟩
      next e =>
        obtain ⟨a, b, c⟩ := ih h
        refine ⟨by omega, b, fun i hi hl => ?_⟩
        by_cases x : i.1 = t
        · have : i = ⟨t, ht⟩ := Fin.ext x
          rw [this]; exact e
        · exact c i hi (by omega)
    next ht =>
      obtain ⟨a, b, c⟩ := ih h
      exact ⟨by omega, b, fun i hi hl => c i hi (by omega)⟩

theorem last_none {l : L} {t : Nat} (h : last lit l t = none) :
    ∀ i : Fin N, i.1 < t → lit i ≠ l := by
  induction t with
  | zero => intro i hi; omega
  | succ t ih =>
    unfold last at h
    split at h
    next ht =>
      split at h
      next e => cases h
      next e =>
        intro i hi
        by_cases x : i.1 = t
        · have : i = ⟨t, ht⟩ := Fin.ext x
          rw [this]; exact e
        · exact ih h i (by omega)
    next ht => exact fun i hi => ih h i (by omega)

theorem prev_lt {i j : Fin N} (h : prev lit i = some j) : j.1 < i.1 := (last_some h).1
theorem prev_lit {i j : Fin N} (h : prev lit i = some j) : lit j = lit i :=
  (last_some h).2.1

/-- A use has at most one successor. -/
theorem prev_inj {i i' j : Fin N} (h : prev lit i = some j) (h' : prev lit i' = some j) :
    i = i' := by
  have e : lit i = lit i' := (prev_lit h).symm.trans (prev_lit h')
  apply Fin.ext
  by_cases a : i.1 < i'.1
  · exact absurd e ((last_some h').2.2 i (prev_lt h) a)
  · by_cases b : i'.1 < i.1
    · exact absurd e.symm ((last_some h).2.2 i' (prev_lt h') b)
    · omega

/-- A literal has at most one first use. -/
theorem first_inj {i i' : Fin N} (h : prev lit i = none) (h' : prev lit i' = none)
    (e : lit i = lit i') : i = i' := by
  apply Fin.ext
  by_cases a : i.1 < i'.1
  · exact absurd e (last_none h' i a)
  · by_cases b : i'.1 < i.1
    · exact absurd e.symm (last_none h i' b)
    · omega

end

/-! ## Clause puzzles -/

/-- A literal names a switch and one of its two positions. -/
abbrev Lit (n : Nat) := Fin n × Bool

def Holds {n : Nat} (x : Fin n → Bool) (l : Lit n) : Prop := x l.1 = l.2

instance {n : Nat} (x : Fin n → Bool) (l : Lit n) : Decidable (Holds x l) :=
  inferInstanceAs (Decidable (_ = _))

/-- `m` clauses with three literals each. A literal may be repeated, so shorter clauses are
included. -/
abbrev Clauses (n m : Nat) := Fin m → Fin 3 → Lit n

def Sat {n m : Nat} (C : Clauses n m) (x : Fin n → Bool) : Prop := ∀ j, ∃ k, Holds x (C j k)

/-- No clause names both positions of one switch. Such a clause always holds and can be left
out. -/
def Plain {n m : Nat} (C : Clauses n m) : Prop :=
  ∀ j k k', (C j k).1 = (C j k').1 → (C j k).2 = (C j k').2

/-- `Solve C x w y`: the switches `w`, flipped one after the other, lead from `x` to `y`, and every
position on the way satisfies all clauses. -/
inductive Solve {n m : Nat} (C : Clauses n m) :
    (Fin n → Bool) → List (Fin n) → (Fin n → Bool) → Prop
  | rest {x : Fin n → Bool} : Sat C x → Solve C x [] x
  | flip {x y z : Fin n → Bool} {v : Fin n} {w : List (Fin n)} : Sat C x → y v = !x v →
      (∀ u, u ≠ v → y u = x u) → Solve C y w z → Solve C x (v :: w) z

/-! ## The machine of a clause puzzle -/

/-- The balls: one for each switch, one relay for each use of a literal in a clause, one for each
clause. -/
inductive Ball (n m : Nat)
  | switch (v : Fin n)
  | relay (i : Fin (3 * m))
  | clause (j : Fin m)
  deriving DecidableEq

/-- Switches and relays have two stations. For a relay `true` means raised. A clause ball has
three stations. -/
def Place {n m : Nat} : Ball n m → Type
  | .switch _ => Bool
  | .relay _ => Bool
  | .clause _ => Fin 3

section
variable {n m : Nat} (C : Clauses n m)

/-- The literal of use `i`. The uses 3j, 3j+1, 3j+2 belong to clause `j`. -/
def lit (i : Fin (3 * m)) : Lit n :=
  C ⟨i.1 / 3, by omega⟩ ⟨i.1 % 3, by omega⟩

def use (j : Fin m) (k : Fin 3) : Fin (3 * m) := ⟨3 * j.1 + k.1, by omega⟩

/-- The pairs of stations that may not both be occupied. -/
def clash : (b : Ball n m) → Place b → (c : Ball n m) → Place c → Prop
  | .relay i, p, .relay j, q => p = true ∧ q = false ∧ prev (lit C) i = some j
  | .relay i, p, .switch v, q => p = true ∧ prev (lit C) i = none ∧ (v, !q) = lit C i
  | .clause j, k, .relay i, q => q = false ∧ i = use j k
  | _, _, _, _ => False

/-- **The machine.** Switches and relays move on a segment, clause balls on a ring of three
stations. -/
def machine : Machine where
  Ball := Ball n m
  Place := Place
  track := fun _ p q => p ≠ q
  clash := clash C

/-- The switches are shown, everything else is hidden. -/
def names : (machine C).Label (Fin n)
  | .switch v, _, _ => some v
  | .relay _, _, _ => none
  | .clause _, _, _ => none

def make (x : Fin n → Bool) (y : Fin (3 * m) → Bool) (c : Fin m → Fin 3) : (machine C).State
  | .switch v => x v
  | .relay i => y i
  | .clause j => c j

def read (σ : (machine C).State) : Fin n → Bool := fun v => σ (.switch v)
def relays (σ : (machine C).State) : Fin (3 * m) → Bool := fun i => σ (.relay i)
def chosen (σ : (machine C).State) : Fin m → Fin 3 := fun j => σ (.clause j)

theorem make_eq (σ : (machine C).State) : make C (read C σ) (relays C σ) (chosen C σ) = σ := by
  funext b; cases b <;> rfl

theorem even : (machine C).Even (names C) :=
  ⟨fun _ _ _ h e => h e.symm, fun b _ _ => by cases b <;> rfl⟩

variable {C}

theorem lit_use (j : Fin m) (k : Fin 3) : lit C (use j k) = C j k := by
  have a : (3 * j.1 + k.1) / 3 = j.1 := by omega
  have b : (3 * j.1 + k.1) % 3 = k.1 := by omega
  unfold lit use
  congr 1
  · congr 1
  · exact Fin.ext b

/-! ### Legal states -/

theorem legal_iff {x : Fin n → Bool} {y : Fin (3 * m) → Bool} {c : Fin m → Fin 3} :
    (machine C).Legal (make C x y c) ↔
      (∀ i j, prev (lit C) i = some j → y i = true → y j = true) ∧
      (∀ i, prev (lit C) i = none → y i = true → Holds x (lit C i)) ∧
      ∀ j, y (use j (c j)) = true := by
  constructor
  · intro l
    refine ⟨fun i j e h => ?_, fun i e h => ?_, fun j => ?_⟩
    · have ne : (Ball.relay i : Ball n m) ≠ .relay j := by
        intro q; cases q; exact absurd (prev_lt e) (Nat.lt_irrefl _)
      have := l (.relay i) (.relay j) ne
      cases q : y j with
      | true => rfl
      | false => exact absurd ⟨h, q, e⟩ this
    · have := l (.relay i) (.switch (lit C i).1) (by intro q; cases q)
      by_cases q : Holds x (lit C i)
      · exact q
      · refine absurd ⟨h, e, ?_⟩ this
        have : (!x (lit C i).1) = (lit C i).2 := by
          unfold Holds at q
          cases a : x (lit C i).1 <;> cases b : (lit C i).2 <;> simp_all
        show ((lit C i).1, !x (lit C i).1) = lit C i
        rw [this]
    · have := l (.clause j) (.relay (use j (c j))) (by intro q; cases q)
      cases q : y (use j (c j)) with
      | true => rfl
      | false => exact absurd ⟨q, rfl⟩ this
  · intro ⟨a, b, d⟩ p q _ h
    cases p with
    | switch v => exact h
    | relay i =>
      cases q with
      | switch v =>
        obtain ⟨h1, h2, h3⟩ := h
        have := b i h2 h1
        unfold Holds at this
        rw [← h3] at this
        have t : x v = !x v := this
        cases q : x v <;> simp [q] at t
      | relay j =>
        obtain ⟨h1, h2, h3⟩ := h
        have := a i j h3 h1
        have t : y j = false := h2
        rw [this] at t; cases t
      | clause j => exact h
    | clause j =>
      cases q with
      | switch v => exact h
      | clause j => exact h
      | relay i =>
        obtain ⟨h1, h2⟩ := h
        have t : y i = false := h1
        have := d j
        rw [show use j (c j) = i from h2.symm, t] at this; cases this

/-- A raised relay tells the truth about its switch. -/
theorem raised_true {x : Fin n → Bool} {y : Fin (3 * m) → Bool} {c : Fin m → Fin 3}
    (l : (machine C).Legal (make C x y c)) : ∀ i, y i = true → Holds x (lit C i) := by
  obtain ⟨a, b, _⟩ := legal_iff.mp l
  have : ∀ t, ∀ i : Fin (3 * m), i.1 < t → y i = true → Holds x (lit C i) := by
    intro t
    induction t with
    | zero => intro i hi; omega
    | succ t ih =>
      intro i hi h
      cases e : prev (lit C) i with
      | none => exact b i e h
      | some j => rw [← prev_lit e]; exact ih j (by have := prev_lt e; omega) (a i j e h)
  exact fun i => this (i.1 + 1) i (Nat.lt_succ_self _)

/-- Every legal state of the machine shows a legal position of the puzzle. -/
theorem legal_sat {σ : (machine C).State} (l : (machine C).Legal σ) : Sat C (read C σ) := by
  rw [← make_eq C σ] at l
  intro j
  have := raised_true l _ ((legal_iff.mp l).2.2 j)
  rw [lit_use] at this
  exact ⟨_, this⟩

/-- All relays that may be raised are raised. -/
def full (C : Clauses n m) (x : Fin n → Bool) (i : Fin (3 * m)) : Bool := decide (Holds x (lit C i))

theorem full_legal {x : Fin n → Bool} {c : Fin m → Fin 3} (h : ∀ j, Holds x (C j (c j))) :
    (machine C).Legal (make C x (full C x) c) := by
  refine legal_iff.mpr ⟨fun i j e t => ?_, fun i _ t => ?_, fun j => ?_⟩
  · unfold full at *; rw [prev_lit e]; exact t
  · exact of_decide_eq_true t
  · unfold full; rw [lit_use]; exact decide_eq_true (h j)

/-- Every legal position of the puzzle is shown. -/
theorem shown {x : Fin n → Bool} (h : Sat C x) : ∃ σ, (machine C).Legal σ ∧ read C σ = x := by
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice h
  exact ⟨_, full_legal hc, rfl⟩

/-! ### Hidden moves join all states with the same reading -/

theorem raise {x : Fin n → Bool} {y y' : Fin (3 * m) → Bool} {c : Fin m → Fin 3}
    (l : (machine C).Legal (make C x y c)) (l' : (machine C).Legal (make C x y' c))
    (le : ∀ i, y i = true → y' i = true) :
    ∃ h, h ≤ 3 * m ∧ (machine C).Play (names C) (make C x y c) [] h (make C x y' c) := by
  let z : Nat → Fin (3 * m) → Bool := fun t i => if i.1 < t then y' i else y i
  obtain ⟨a, b, d⟩ := legal_iff.mp l
  obtain ⟨a', b', d'⟩ := legal_iff.mp l'
  have := Machine.row (M := machine C) (S := names C) (fun t => make C x (z t) c) (3 * m)
    (fun t _ => legal_iff.mpr ⟨fun i j e h => by
        have lt := prev_lt e
        by_cases p : i.1 < t
        · have q : j.1 < t := by omega
          simp only [z, p, q, if_true] at h ⊢; exact a' i j e h
        · simp only [z, p, if_false] at h ⊢
          have := a i j e h
          split
          · exact le j this
          · exact this,
      fun i e h => by
        by_cases p : i.1 < t
        · simp only [z, p, if_true] at h; exact b' i e h
        · simp only [z, p, if_false] at h; exact b i e h,
      fun j => by
        show (if _ then _ else _) = true
        split
        · exact d' j
        · exact d j⟩)
    (fun t ht => by
      have other : ∀ i : Fin (3 * m), i ≠ ⟨t, ht⟩ → z (t + 1) i = z t i := fun i hi => by
        have : i.1 ≠ t := fun e => hi (Fin.ext e)
        by_cases p : i.1 < t
        · have q : i.1 < t + 1 := by omega
          simp only [z, p, q, if_true]
        · have q : ¬ i.1 < t + 1 := by omega
          simp only [z, p, q, if_false]
      by_cases s : z t ⟨t, ht⟩ = z (t + 1) ⟨t, ht⟩
      · left
        have same : z t = z (t + 1) := by
          funext i
          by_cases p : i = ⟨t, ht⟩
          · rw [p]; exact s
          · exact (other i p).symm
        show make C x (z t) c = make C x (z (t + 1)) c
        rw [same]
      · right
        refine ⟨Ball.relay ⟨t, ht⟩, fun b nb => ?_, s, rfl⟩
        cases b with
        | switch v => rfl
        | clause j => rfl
        | relay i => exact other i (fun e => nb (by rw [e])))
  have e0 : z 0 = y := by funext i; simp [z]
  have e1 : z (3 * m) = y' := by funext i; simp [z, i.2]
  simp only [e0, e1] at this
  exact this

theorem rechoose {x : Fin n → Bool} {c c' : Fin m → Fin 3} (h : ∀ j, Holds x (C j (c j)))
    (h' : ∀ j, Holds x (C j (c' j))) :
    ∃ k, k ≤ m ∧ (machine C).Play (names C) (make C x (full C x) c) [] k
      (make C x (full C x) c') := by
  let z : Nat → Fin m → Fin 3 := fun t j => if j.1 < t then c' j else c j
  have := Machine.row (M := machine C) (S := names C) (fun t => make C x (full C x) (z t)) m
    (fun t _ => full_legal (fun j => by
      by_cases p : j.1 < t
      · simp only [z, p, if_true]; exact h' j
      · simp only [z, p, if_false]; exact h j))
    (fun t ht => by
      have other : ∀ i : Fin m, i ≠ ⟨t, ht⟩ → z (t + 1) i = z t i := fun i hi => by
        have : i.1 ≠ t := fun e => hi (Fin.ext e)
        by_cases p : i.1 < t
        · have q : i.1 < t + 1 := by omega
          simp only [z, p, q, if_true]
        · have q : ¬ i.1 < t + 1 := by omega
          simp only [z, p, q, if_false]
      by_cases s : z t ⟨t, ht⟩ = z (t + 1) ⟨t, ht⟩
      · left
        have same : z t = z (t + 1) := by
          funext i
          by_cases p : i = ⟨t, ht⟩
          · rw [p]; exact s
          · exact (other i p).symm
        show make C x (full C x) (z t) = make C x (full C x) (z (t + 1))
        rw [same]
      · right
        refine ⟨Ball.clause ⟨t, ht⟩, fun b nb => ?_, s, rfl⟩
        cases b with
        | switch v => rfl
        | relay i => rfl
        | clause i => exact other i (fun e => nb (by rw [e])))
  have e0 : z 0 = c := by funext i; simp [z]
  have e1 : z m = c' := by funext i; simp [z, i.2]
  simp only [e0, e1] at this
  exact this

/-- **No hidden dead ends.** Two legal states with the same reading are joined by at most 7m hidden
moves. -/
theorem joined {σ τ : (machine C).State} (l : (machine C).Legal σ) (l' : (machine C).Legal τ)
    (e : read C σ = read C τ) : ∃ h, h ≤ 7 * m ∧ (machine C).Play (names C) σ [] h τ := by
  rw [← make_eq C σ] at l ⊢
  rw [← make_eq C τ, ← e] at l' ⊢
  have holds : ∀ {y c}, (machine C).Legal (make C (read C σ) y c) →
      ∀ j, Holds (read C σ) (C j (c j)) := fun l j => by
    have := raised_true l _ ((legal_iff.mp l).2.2 j)
    rwa [lit_use] at this
  obtain ⟨h1, b1, p1⟩ := raise l (full_legal (holds l)) (fun i t => decide_eq_true (raised_true l i t))
  obtain ⟨h2, b2, p2⟩ := rechoose (holds l) (holds l')
  obtain ⟨h3, b3, p3⟩ :=
    raise l' (full_legal (holds l')) (fun i t => decide_eq_true (raised_true l' i t))
  exact ⟨h1 + h2 + h3, by omega, (p1.trans p2).trans (p3.reverse (even C))⟩

/-- Every legal flip of the puzzle is one legal move of the machine at a suitable hidden state. -/
theorem flip_lifts (pl : Plain C) {x y : Fin n → Bool} {v : Fin n} (sx : Sat C x) (sy : Sat C y)
    (e : y v = !x v) (o : ∀ u, u ≠ v → y u = x u) :
    ∃ σ τ, read C σ = x ∧ read C τ = y ∧ (machine C).Step σ τ (.switch v) := by
  have both : ∀ j, ∃ k, Holds x (C j k) ∧ Holds y (C j k) := by
    intro j
    obtain ⟨k, hk⟩ := sx j
    obtain ⟨k', hk'⟩ := sy j
    by_cases a : (C j k).1 = v
    · by_cases b : (C j k').1 = v
      · have t := pl j k k' (a.trans b.symm)
        unfold Holds at hk hk'
        rw [a] at hk; rw [b, e, hk, t] at hk'
        cases q : (C j k').2 <;> simp [q] at hk'
      · exact ⟨k', by unfold Holds at *; rw [← o _ b]; exact hk', hk'⟩
    · exact ⟨k, hk, by unfold Holds at *; rw [o _ a]; exact hk⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice both
  let z : Fin (3 * m) → Bool := fun i => full C x i && full C y i
  have zt : ∀ i, z i = true ↔ Holds x (lit C i) ∧ Holds y (lit C i) := fun i => by
    simp [z, full, Bool.and_eq_true, decide_eq_true_eq]
  have lx : (machine C).Legal (make C x z c) := legal_iff.mpr
    ⟨fun i j p t => by rw [zt] at *; rw [prev_lit p]; exact t, fun i _ t => ((zt i).mp t).1,
      fun j => (zt _).mpr (by rw [lit_use]; exact hc j)⟩
  have ly : (machine C).Legal (make C y z c) := legal_iff.mpr
    ⟨fun i j p t => by rw [zt] at *; rw [prev_lit p]; exact t, fun i _ t => ((zt i).mp t).2,
      fun j => (zt _).mpr (by rw [lit_use]; exact hc j)⟩
  refine ⟨make C x z c, make C y z c, rfl, rfl, lx, ly, fun b nb => ?_, ?_⟩
  · cases b with
    | switch u => exact o u (fun q => nb (by rw [q]))
    | relay i => rfl
    | clause j => rfl
  · show x v ≠ y v
    rw [e]; cases x v <;> simp

/-- Every play of the machine shows a play of the puzzle. -/
theorem project {σ τ : (machine C).State} {w : List (Fin n)} {h : Nat}
    (p : (machine C).Play (names C) σ w h τ) : Solve C (read C σ) w (read C τ) := by
  induction p with
  | rest l => exact Solve.rest (legal_sat l)
  | @hidden σ τ υ b w h s e _ ih =>
    have : read C σ = read C τ := by
      funext v
      refine (s.rest (.switch v) (fun q => ?_)).symm
      subst q; cases e
    rw [this]; exact ih
  | @shown σ τ υ b v w h s e _ ih =>
    cases b with
    | relay i => cases e
    | clause j => cases e
    | switch u =>
      cases e
      refine Solve.flip (legal_sat s.before) ?_ (fun u hu => s.rest (.switch u) ?_) ih
      · have : read C σ v ≠ read C τ v := s.along
        show read C τ v = !read C σ v
        cases a : read C σ v <;> cases b : read C τ v <;> simp_all
      · intro q; cases q; exact hu rfl

theorem Solve.start {x y : Fin n → Bool} {w : List (Fin n)} (s : Solve C x w y) : Sat C x := by
  cases s with
  | rest h => exact h
  | flip h _ _ _ => exact h

/-- Every play of the puzzle can be played on the machine from every hidden state to every hidden
state. -/
theorem lift (pl : Plain C) {x y : Fin n → Bool} {w : List (Fin n)} (s : Solve C x w y) :
    ∀ {σ τ : (machine C).State}, (machine C).Legal σ → (machine C).Legal τ → read C σ = x →
      read C τ = y → ∃ h, h ≤ 7 * m * (w.length + 1) ∧ (machine C).Play (names C) σ w h τ := by
  induction s with
  | rest _ =>
    intro σ τ l l' e e'
    obtain ⟨h, b, p⟩ := joined l l' (e.trans e'.symm)
    exact ⟨h, by simpa using b, p⟩
  | @flip x y z v w sx e o s ih =>
    intro σ τ l l' ex ez
    obtain ⟨α, β, ra, rb, st⟩ := flip_lifts pl sx s.start e o
    obtain ⟨h, b, p⟩ := joined l st.before (ex.trans ra.symm)
    obtain ⟨k, d, q⟩ := ih st.after l' rb ez
    refine ⟨h + k, ?_, p.trans (Machine.Play.shown st rfl q)⟩
    have : 7 * m * ((v :: w).length + 1) = 7 * m * (w.length + 1) + 7 * m := by
      rw [List.length_cons, Nat.mul_succ]
    omega

/-- **The marble machine is the clause puzzle.** From any legal state to any legal state, whatever
the hidden balls do, the machine can be played with the shown moves `w` exactly when the puzzle can
be played with the flips `w`. -/
theorem same_plays (pl : Plain C) {σ τ : (machine C).State} (l : (machine C).Legal σ)
    (l' : (machine C).Legal τ) (w : List (Fin n)) :
    (∃ h, (machine C).Play (names C) σ w h τ) ↔ Solve C (read C σ) w (read C τ) :=
  ⟨fun ⟨_, p⟩ => project p, fun s => (lift pl s l l' rfl rfl).elim fun h p => ⟨h, p.2⟩⟩

/-- The same when balls move at once and are on the way. Whatever the observer notes in such a
motion is a play of the puzzle. -/
theorem motion_sound {σ₀ σ : (machine C).State} {w : List (Fin n)}
    {O : (b : Ball n m) → Place b → Prop} (p : (machine C).Motion (names C) σ₀ w O σ) :
    Solve C (read C σ₀) w (read C σ) := by
  obtain ⟨_, q⟩ := p.play
  exact project q

/-! ### Few clashes and few balls -/

/-- Every station clashes with at most two other stations. -/
theorem two_clashes (b : Ball n m) (p : Place b) :
    ∃ L : List ((c : Ball n m) × Place c), L.length ≤ 2 ∧
      ∀ c q, (machine C).Against b p c q → (⟨c, q⟩ : (c : Ball n m) × Place c) ∈ L := by
  cases b with
  | switch v =>
    by_cases h : ∃ i, prev (lit C) i = none ∧ lit C i = (v, !p)
    · obtain ⟨i, e, t⟩ := h
      refine ⟨[⟨.relay i, true⟩], by simp, fun c q a => ?_⟩
      rcases a with a | a
      · cases c <;> exact a.elim
      · cases c with
        | switch u => exact a.elim
        | clause j => exact a.elim
        | relay i' =>
          obtain ⟨a1, a2, a3⟩ := a
          have : i' = i := first_inj a2 e (a3.symm.trans t.symm)
          subst this; cases a1; simp
    · refine ⟨[], by simp, fun c q a => ?_⟩
      rcases a with a | a
      · cases c <;> exact a.elim
      · cases c with
        | switch u => exact a.elim
        | clause j => exact a.elim
        | relay i' => exact absurd ⟨i', a.2.1, a.2.2.symm⟩ h
  | clause j =>
    refine ⟨[⟨.relay (use j p), false⟩], by simp, fun c q a => ?_⟩
    rcases a with a | a
    · cases c with
      | switch u => exact a.elim
      | clause j => exact a.elim
      | relay i => obtain ⟨a1, a2⟩ := a; subst a2; cases a1; simp
    · cases c <;> exact a.elim
  | relay i =>
    cases p with
    | true =>
      cases e : prev (lit C) i with
      | none =>
        refine ⟨[⟨.switch (lit C i).1, !(lit C i).2⟩], by simp, fun c q a => ?_⟩
        rcases a with a | a
        · cases c with
          | switch u =>
            have t := a.2.2
            have : lit C i = (u, !(show Bool from q)) := t.symm
            rw [this]; simp [show (show Bool from q) = q from rfl]
          | clause j => exact a.elim
          | relay j => have := a.2.2; rw [e] at this; cases this
        · cases c with
          | switch u => exact a.elim
          | clause j => cases a.1
          | relay j => cases a.2.1
      | some j =>
        refine ⟨[⟨.relay j, false⟩], by simp, fun c q a => ?_⟩
        rcases a with a | a
        · cases c with
          | switch u => have := a.2.1; rw [e] at this; cases this
          | clause j => exact a.elim
          | relay j' =>
            obtain ⟨_, a2, a3⟩ := a
            rw [e] at a3; cases a3; cases a2; simp
        · cases c with
          | switch u => exact a.elim
          | clause j => cases a.1
          | relay j => cases a.2.1
    | false =>
      let z : (c : Ball n m) × Place c := ⟨.clause ⟨i.1 / 3, by omega⟩, (⟨i.1 % 3, by omega⟩ : Fin 3)⟩
      have hz : ∀ (j : Fin m) (k : Fin 3), i = use j k →
          (⟨.clause j, k⟩ : (c : Ball n m) × Place c) = z := by
        intro j k t
        have a : i.1 = 3 * j.1 + k.1 := congrArg Fin.val t
        have b1 : (⟨i.1 / 3, by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
        have b2 : (⟨i.1 % 3, by omega⟩ : Fin 3) = k := Fin.ext (by simp; omega)
        show _ = (⟨.clause _, _⟩ : (c : Ball n m) × Place c)
        rw [b1, b2]
      by_cases h : ∃ i', prev (lit C) i' = some i
      · obtain ⟨i', e⟩ := h
        refine ⟨[z, ⟨.relay i', true⟩], by simp, fun c q a => ?_⟩
        rcases a with a | a
        · cases c with
          | switch u => cases a.1
          | clause j => exact a.elim
          | relay j => cases a.1
        · cases c with
          | switch u => exact a.elim
          | clause j => rw [hz j q a.2]; simp
          | relay j =>
            obtain ⟨a1, _, a3⟩ := a
            have := prev_inj a3 e
            subst this; cases a1; simp
      · refine ⟨[z], by simp, fun c q a => ?_⟩
        rcases a with a | a
        · cases c with
          | switch u => cases a.1
          | clause j => exact a.elim
          | relay j => cases a.1
        · cases c with
          | switch u => exact a.elim
          | clause j => rw [hz j q a.2]; simp
          | relay j => exact absurd ⟨j, a.2.2⟩ h

/-- Every ball can get in the way of at most three other balls. -/
theorem three_neighbors (b : Ball n m) :
    ∃ L : List (Ball n m), L.length ≤ 3 ∧
      ∀ p c q, (machine C).Against b p c q → c ∈ L := by
  cases b with
  | switch v =>
    have one : ∀ a : Bool, ∃ L : List (Ball n m), L.length ≤ 1 ∧
        ∀ i, prev (lit C) i = none → lit C i = (v, a) → Ball.relay i ∈ L := by
      intro a
      by_cases h : ∃ i, prev (lit C) i = none ∧ lit C i = (v, a)
      · obtain ⟨i, e, t⟩ := h
        exact ⟨[.relay i], by simp, fun i' e' t' => by
          rw [first_inj e' e (t'.trans t.symm)]; simp⟩
      · exact ⟨[], by simp, fun i e t => absurd ⟨i, e, t⟩ h⟩
    obtain ⟨L, hL, a⟩ := one true
    obtain ⟨K, hK, b⟩ := one false
    refine ⟨L ++ K, by rw [List.length_append]; omega, fun p c q h => ?_⟩
    rcases h with h | h
    · cases c <;> exact h.elim
    · cases c with
      | switch u => exact h.elim
      | clause j => exact h.elim
      | relay i =>
        obtain ⟨_, e, t⟩ := h
        rw [List.mem_append]
        have p' : (show Bool from p) = true ∨ (show Bool from p) = false := by
          cases (show Bool from p) <;> simp
        rcases p' with x | x
        · exact .inr (b i e (by rw [← t, show p = true from x]; rfl))
        · exact .inl (a i e (by rw [← t, show p = false from x]; rfl))
  | clause j =>
    refine ⟨[.relay (use j 0), .relay (use j 1), .relay (use j 2)], by simp, fun p c q h => ?_⟩
    rcases h with h | h
    · cases c with
      | switch u => exact h.elim
      | clause j => exact h.elim
      | relay i =>
        rw [h.2]
        have : ∀ k : Fin 3, Ball.relay (use j k) ∈
            [(.relay (use j 0) : Ball n m), .relay (use j 1), .relay (use j 2)] := by
          intro k
          match k with
          | 0 => simp
          | 1 => simp
          | 2 => simp
        exact this p
    · cases c <;> exact h.elim
  | relay i =>
    have up : ∃ L : List (Ball n m), L.length ≤ 1 ∧
        ∀ i', prev (lit C) i' = some i → Ball.relay i' ∈ L := by
      by_cases h : ∃ i', prev (lit C) i' = some i
      · obtain ⟨i', e⟩ := h
        exact ⟨[.relay i'], by simp, fun i'' e' => by rw [prev_inj e' e]; simp⟩
      · exact ⟨[], by simp, fun i e => absurd ⟨i, e⟩ h⟩
    have down : ∃ L : List (Ball n m), L.length ≤ 1 ∧
        (∀ j, prev (lit C) i = some j → Ball.relay j ∈ L) ∧
        (prev (lit C) i = none → Ball.switch (lit C i).1 ∈ L) := by
      cases e : prev (lit C) i with
      | none => exact ⟨[.switch (lit C i).1], by simp, by simp, by simp⟩
      | some j => exact ⟨[.relay j], by simp, by simp, by simp⟩
    obtain ⟨L, hL, a⟩ := up
    obtain ⟨K, hK, b, d⟩ := down
    refine ⟨.clause ⟨i.1 / 3, by omega⟩ :: (L ++ K), by
      rw [List.length_cons, List.length_append]; omega, fun p c q h => ?_⟩
    rw [List.mem_cons, List.mem_append]
    rcases h with h | h
    · cases c with
      | switch u =>
        have t : u = (lit C i).1 := congrArg Prod.fst h.2.2
        rw [t]; exact .inr (.inr (d h.2.1))
      | clause j => exact h.elim
      | relay j => exact .inr (.inr (b j h.2.2))
    · cases c with
      | switch u => exact h.elim
      | clause j =>
        left
        have t : i.1 = 3 * j.1 + q.1 := congrArg Fin.val h.2
        congr 1
        exact Fin.ext (by simp; omega)
      | relay j => exact .inr (.inl (a j h.2.2))

/-- The list of all balls. -/
def balls (n m : Nat) : List (Ball n m) :=
  (numbers n).map .switch ++ ((numbers (3 * m)).map .relay ++ (numbers m).map .clause)

/-- There are n + 4m balls. -/
theorem ball_count : (balls n m).length = n + 4 * m ∧ (balls n m).Nodup ∧
    ∀ b, b ∈ balls n m := by
  refine ⟨by simp [balls, numbers_length]; omega, ?_, fun b => ?_⟩
  · unfold balls List.Nodup
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_map, List.pairwise_map,
      List.pairwise_map]
    refine ⟨(numbers_nodup n).imp fun h e => h (by cases e; rfl),
      ⟨(numbers_nodup _).imp fun h e => h (by cases e; rfl),
        (numbers_nodup m).imp fun h e => h (by cases e; rfl), ?_⟩, ?_⟩
    · intro a ha b hb e
      rw [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, rfl⟩ := hb; cases e
    · intro a ha b hb e
      rw [List.mem_append, List.mem_map, List.mem_map] at hb
      rw [List.mem_map] at ha
      obtain ⟨_, _, rfl⟩ := ha
      rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases e
  · cases b <;> simp [balls, numbers_mem]

end

end MarbleLogic

/-! # Whole puzzles

A position is a picture of `n` bits. A circuit of `g` gates looks at two pictures and accepts or
rejects. The machine holds two pictures and a flag ball that says which of them is shown. -/

namespace MarbleLogic
namespace Whole

abbrev Pic (n : Nat) := Fin n → Bool

/-- A wire is a bit of one of the two pictures or a gate. -/
abbrev Wire (n g : Nat) := (Bool × Fin n) ⊕ Fin g

/-- A wire together with a value that it should have. -/
abbrev Need (n g : Nat) := Wire n g × Bool

/-- Gate `w` is on exactly when its two inputs `gate w false` and `gate w true` have the stated
values. This covers AND, OR, NAND and NOR gates with negations. The circuit accepts when `out` is
met. Gates read earlier gates only. -/
structure Circuit (n g : Nat) where
  gate : Fin g → Bool → Need n g
  out : Need n g
  order : ∀ w k v, (gate w k).1 = .inr v → v.1 < w.1

section
variable {n g : Nat}

def value (X : Bool → Pic n) (val : Fin g → Bool) : Wire n g → Bool
  | .inl (s, i) => X s i
  | .inr w => val w

def runs (K : Circuit n g) (X : Bool → Pic n) : Nat → Fin g → Bool
  | 0, _ => false
  | t + 1, w => decide (value X (runs K X t) (K.gate w false).1 = (K.gate w false).2) &&
      decide (value X (runs K X t) (K.gate w true).1 = (K.gate w true).2)

/-- The value of every gate on the pictures `X false` and `X true`. -/
def val (K : Circuit n g) (X : Bool → Pic n) : Fin g → Bool := runs K X g

/-- The wire has the stated value. -/
def Met (K : Circuit n g) (X : Bool → Pic n) (a : Need n g) : Prop :=
  value X (val K X) a.1 = a.2

instance (K : Circuit n g) (X : Bool → Pic n) (a : Need n g) : Decidable (Met K X a) :=
  inferInstanceAs (Decidable (_ = _))

def opp (a : Need n g) : Need n g := (a.1, !a.2)

def pair (p q : Pic n) : Bool → Pic n
  | false => p
  | true => q

/-- The circuit accepts the two pictures. -/
def Accepts (K : Circuit n g) (p q : Pic n) : Prop := Met K (pair p q) K.out

variable {K : Circuit n g} {X : Bool → Pic n}

theorem met_opp {a : Need n g} : Met K X (opp a) ↔ ¬ Met K X a := by
  unfold Met opp
  cases value X (val K X) a.1 <;> cases a.2 <;> simp

theorem runs_stable : ∀ t (w : Fin g), w.1 < t → runs K X t w = runs K X (t + 1) w := by
  intro t
  induction t with
  | zero => intro w h; omega
  | succ t ih =>
    intro w h
    have key : ∀ k, value X (runs K X t) (K.gate w k).1 = value X (runs K X (t + 1)) (K.gate w k).1 := by
      intro k
      cases e : (K.gate w k).1 with
      | inl a => rfl
      | inr v => have := K.order w k v e; exact ih v (by omega)
    show (decide _ && decide _) = (decide _ && decide _)
    rw [key false, key true]

theorem on_iff (w : Fin g) : val K X w = true ↔ ∀ k, Met K X (K.gate w k) := by
  have : val K X w = runs K X (g + 1) w := runs_stable g w w.2
  rw [this]
  show (decide _ && decide _) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun h k => by cases k; exact h.1; exact h.2, fun h => ⟨h false, h true⟩⟩

theorem off_iff (w : Fin g) : val K X w = false ↔ ∃ k, Met K X (opp (K.gate w k)) := by
  constructor
  · intro h
    by_cases a : Met K X (K.gate w false)
    · by_cases b : Met K X (K.gate w true)
      · have := (on_iff (K := K) (X := X) w).mpr (fun k => by cases k; exact a; exact b)
        rw [h] at this; cases this
      · exact ⟨true, met_opp.mpr b⟩
    · exact ⟨false, met_opp.mpr a⟩
  · intro ⟨k, h⟩
    cases e : val K X w with
    | false => rfl
    | true => exact absurd ((on_iff w).mp e k) (met_opp.mp h)

/-! ## Uses -/

/-- What use number `i` needs. Gate `w` has the uses 4w to 4w+3: both inputs as stated, for the
claim that the gate is on, and both inputs the other way, for the claim that it is off. The last
use belongs to the flag. -/
def thing (K : Circuit n g) (i : Fin (4 * g + 1)) : Need n g :=
  if h : i.1 = 4 * g then K.out
  else if i.1 % 4 = 0 then K.gate ⟨i.1 / 4, by omega⟩ false
  else if i.1 % 4 = 1 then K.gate ⟨i.1 / 4, by omega⟩ true
  else if i.1 % 4 = 2 then opp (K.gate ⟨i.1 / 4, by omega⟩ false)
  else opp (K.gate ⟨i.1 / 4, by omega⟩ true)

def useOn (w : Fin g) (k : Bool) : Fin (4 * g + 1) :=
  ⟨4 * w.1 + (if k then 1 else 0), by split <;> omega⟩

def useOff (w : Fin g) (k : Bool) : Fin (4 * g + 1) :=
  ⟨4 * w.1 + (if k then 3 else 2), by split <;> omega⟩

theorem thing_top {i : Fin (4 * g + 1)} (h : i.1 = 4 * g) : thing K i = K.out := by
  unfold thing; rw [dif_pos h]

theorem thing_on (w : Fin g) (k : Bool) : thing K (useOn w k) = K.gate w k := by
  cases k
  · have e : (⟨(4 * w.1 + 0) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp)
    unfold thing useOn
    simp only [Bool.false_eq_true, if_false]
    rw [dif_neg (by omega), if_pos (by omega), e]
  · have e : (⟨(4 * w.1 + 1) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp; omega)
    unfold thing useOn
    simp only [if_true]
    rw [dif_neg (by omega), if_neg (by omega), if_pos (by omega), e]

theorem thing_off (w : Fin g) (k : Bool) : thing K (useOff w k) = opp (K.gate w k) := by
  cases k
  · have e : (⟨(4 * w.1 + 2) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp; omega)
    unfold thing useOff
    simp only [Bool.false_eq_true, if_false]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), e]
  · have e : (⟨(4 * w.1 + 3) / 4, by omega⟩ : Fin g) = w := Fin.ext (by simp; omega)
    unfold thing useOff
    simp only [if_true]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), e]

/-! ## The machine -/

/-- The balls. `bit s i` holds bit `i` of picture `s`. `lock s i` keeps it in place. `on w` claims
that gate `w` is on, `off w` claims that it is off, and a relay carries one use. -/
inductive Ball (n g : Nat)
  | bit (s : Bool) (i : Fin n)
  | lock (s : Bool) (i : Fin n)
  | flag
  | on (w : Fin g)
  | off (w : Fin g)
  | relay (i : Fin (4 * g + 1))
  deriving DecidableEq

/-- Two stations, or three stations in a row: `some false`, `none`, `some true`. -/
def Place : Ball n g → Type
  | .bit _ _ => Option Bool
  | .lock _ _ => Bool
  | .flag => Option Bool
  | .on _ => Bool
  | .off _ => Option Bool
  | .relay _ => Bool

/-- On a track with three stations every move begins or ends in the middle. -/
def along : (b : Ball n g) → Place b → Place b → Prop
  | .bit _ _, p, q => p ≠ q ∧ (p = none ∨ q = none)
  | .lock _ _, p, q => p ≠ q
  | .flag, p, q => p ≠ q ∧ (p = none ∨ q = none)
  | .on _, p, q => p ≠ q
  | .off _, p, q => p ≠ q ∧ (p = none ∨ q = none)
  | .relay _, p, q => p ≠ q

/-- The pairs of stations that may not both be occupied. -/
def clash (K : Circuit n g) : (b : Ball n g) → Place b → (c : Ball n g) → Place c → Prop
  | .lock s i, p, .bit t j, q => p = true ∧ q = none ∧ t = s ∧ j = i
  | .lock s i, p, .lock t j, q => p = true ∧ q = false ∧ t = s ∧ j.1 = i.1 + 1
  | .flag, p, .lock s i, q => q = false ∧ i.1 = 0 ∧ p ≠ some (!s)
  | .flag, p, .relay i, q => p = none ∧ q = false ∧ i.1 = 4 * g
  | .on w, p, .relay i, q => p = true ∧ q = false ∧ ∃ k, i = useOn w k
  | .off w, p, .relay i, q => q = false ∧ ∃ k, p = some k ∧ i = useOff w k
  | .relay i, p, .relay j, q => p = true ∧ q = false ∧ prev (thing K) i = some j
  | .relay i, p, .on w, q =>
      p = true ∧ q = false ∧ prev (thing K) i = none ∧ thing K i = (.inr w, true)
  | .relay i, p, .off w, q =>
      p = true ∧ q = none ∧ prev (thing K) i = none ∧ thing K i = (.inr w, false)
  | .relay i, p, .bit s j, q =>
      p = true ∧ prev (thing K) i = none ∧ ∃ v, thing K i = (.inl (s, j), v) ∧ q ≠ some v
  | _, _, _, _ => False

/-- **The machine of a circuit.** No track has a fork or a ring. -/
def machine (K : Circuit n g) : Machine where
  Ball := Ball n g
  Place := Place
  track := along
  clash := clash K

/-- The one shown move: the flag passes between the middle and the far end. -/
def pass (K : Circuit n g) : (machine K).Label Unit
  | .flag, none, some true => some ()
  | .flag, some true, none => some ()
  | _, _, _ => none

theorem even (K : Circuit n g) : (machine K).Even (pass K) := by
  constructor
  · intro b p q h
    cases b <;> first
      | exact ⟨fun e => h.1 e.symm, h.2.symm⟩
      | exact fun e => h e.symm
  · intro b p q
    cases b <;> try rfl
    cases p with
    | none => cases q with
      | none => rfl
      | some q => cases q <;> rfl
    | some p => cases p <;> cases q with
      | none => rfl
      | some q => cases q <;> rfl

def sideOf : Option Bool → Bool
  | some true => true
  | _ => false

/-- Which picture is shown. In the middle the flag still shows the picture `false`. -/
def side (σ : (machine K).State) : Bool := sideOf (σ .flag)

def bits (σ : (machine K).State) (s : Bool) : Pic n := fun i => (σ (.bit s i) : Option Bool).getD false

/-- The shown picture. -/
def pic (σ : (machine K).State) : Pic n := bits σ (side σ)

/-! ### Facts about legal states -/

theorem yes {b : Bool} (h : b = false → False) : b = true := by
  cases b with
  | true => rfl
  | false => exact (h rfl).elim

theorem side_flag (σ : (machine K).State) : (σ .flag : Option Bool) ≠ some (!side σ) := by
  unfold side
  generalize (σ .flag : Option Bool) = f
  cases f with
  | none => simp
  | some v =>
    intro e
    cases v with
    | true => exact absurd (show some true = some false from e) (by decide)
    | false => exact absurd (show some false = some true from e) (by decide)

def lev : Wire n g → Nat
  | .inl _ => 0
  | .inr w => w.1 + 1

theorem gate_lev (w : Fin g) (k : Bool) : lev (K.gate w k).1 ≤ w.1 := by
  cases e : (K.gate w k).1 with
  | inl a => exact Nat.zero_le _
  | inr v => have := K.order w k v e; show v.1 + 1 ≤ _; omega

section
variable {σ : (machine K).State} (l : (machine K).Legal σ)
include l

theorem lock_next {s : Bool} {i j : Fin n} (e : j.1 = i.1 + 1) (h : σ (.lock s i) = true) :
    σ (.lock s j) = true := by
  exact yes fun q => absurd ⟨h, q, rfl, e⟩ (l (.lock s i) (.lock s j) (by intro t; cases t; omega))

/-- The flag locks every bit of the shown picture, and in the middle it locks both pictures. -/
theorem locked {s : Bool} (h : (σ .flag : Option Bool) ≠ some (!s)) (i : Fin n) :
    σ (.lock s i) = true := by
  have : ∀ t, ∀ i : Fin n, i.1 = t → σ (.lock s i) = true := by
    intro t
    induction t with
    | zero =>
      intro i e
      exact yes fun q => absurd ⟨q, e, h⟩ (l .flag (.lock s i) (by intro t; cases t))
    | succ t ih =>
      intro i e
      exact lock_next l (i := ⟨t, by omega⟩) e (ih _ rfl)
  exact this _ i rfl

theorem bit_known {s : Bool} (h : (σ .flag : Option Bool) ≠ some (!s)) (i : Fin n) :
    σ (.bit s i) = some (bits σ s i) := by
  unfold bits
  cases q : (σ (.bit s i) : Option Bool) with
  | some v => rfl
  | none =>
    exact absurd ⟨locked l h i, q, rfl, rfl⟩ (l (.lock s i) (.bit s i) (by intro t; cases t))

/-- Every claim is true: a raised relay, a gate ball that says on, a gate ball that says off. -/
theorem claims_true : ∀ t, (∀ i, lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i)) ∧
    ∀ w : Fin g, w.1 ≤ t → (σ (.on w) = true → val K (bits σ) w = true) ∧
      ((σ (.off w) : Option Bool) ≠ none → val K (bits σ) w = false) := by
  have rails : ∀ t, (∀ i, lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i)) → ∀ w : Fin g, w.1 ≤ t →
      (σ (.on w) = true → val K (bits σ) w = true) ∧
      ((σ (.off w) : Option Bool) ≠ none → val K (bits σ) w = false) := by
    intro t h w hw
    constructor
    · intro o
      refine (on_iff w).mpr fun k => ?_
      have r : σ (.relay (useOn w k)) = true := by
        exact yes fun q => absurd ⟨o, q, k, rfl⟩ (l (.on w) (.relay (useOn w k)) (by intro t; cases t))
      have := h (useOn w k) (by rw [thing_on]; exact Nat.le_trans (gate_lev w k) hw) r
      rwa [thing_on] at this
    · intro o
      cases e : (σ (.off w) : Option Bool) with
      | none => exact absurd e o
      | some k =>
        refine (off_iff w).mpr ⟨k, ?_⟩
        have r : σ (.relay (useOff w k)) = true := by
          exact yes fun q => absurd ⟨q, k, e, rfl⟩ (l (.off w) (.relay (useOff w k)) (by intro t; cases t))
        have := h (useOff w k) (by rw [thing_off]; exact Nat.le_trans (gate_lev w k) hw) r
        rwa [thing_off] at this
  have chain : ∀ t, (∀ i, prev (thing K) i = none → lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i)) → ∀ i, lev (thing K i).1 ≤ t → σ (.relay i) = true →
      Met K (bits σ) (thing K i) := by
    intro t h
    have : ∀ r, ∀ i : Fin (4 * g + 1), i.1 < r → lev (thing K i).1 ≤ t → σ (.relay i) = true →
        Met K (bits σ) (thing K i) := by
      intro r
      induction r with
      | zero => intro i hi; omega
      | succ r ih =>
        intro i hi hl hr
        cases e : prev (thing K) i with
        | none => exact h i e hl hr
        | some j =>
          have lt := prev_lt e
          rw [← prev_lit e] at hl ⊢
          refine ih j (by omega) hl ?_
          exact yes fun q => absurd ⟨hr, q, e⟩ (l (.relay i) (.relay j) (by intro t; cases t; omega))
    exact fun i => this (i.1 + 1) i (Nat.lt_succ_self _)
  have input : ∀ i a v, prev (thing K) i = none → thing K i = (.inl a, v) →
      σ (.relay i) = true → Met K (bits σ) (thing K i) := by
    intro i (s, j) v e h r
    rw [h]
    show (σ (.bit s j) : Option Bool).getD false = v
    by_cases q : (σ (.bit s j) : Option Bool) = some v
    · rw [q]; rfl
    · exact absurd ⟨r, e, v, h, q⟩ (l (.relay i) (.bit s j) (by intro t; cases t))
  intro t
  induction t with
  | zero =>
    have a := chain 0 fun i e h r => by
      cases q : thing K i with
      | mk u v => cases u with
        | inl a => rw [← q]; exact input i a v e q r
        | inr w => rw [q] at h; exact absurd h (by simp [lev])
    exact ⟨a, rails 0 a⟩
  | succ t ih =>
    have a := chain (t + 1) fun i e h r => by
      cases q : thing K i with
      | mk u v => cases u with
        | inl a => rw [← q]; exact input i a v e q r
        | inr w =>
          rw [q] at h
          have hw : w.1 ≤ t := by have : w.1 + 1 ≤ t + 1 := h; omega
          show val K (bits σ) w = v
          cases v with
          | true =>
            refine (ih.2 w hw).1 ?_
            exact yes fun o => absurd ⟨r, o, e, q⟩ (l (.relay i) (.on w) (by intro t; cases t))
          | false =>
            exact (ih.2 w hw).2 fun o => 
              absurd ⟨r, o, e, q⟩ (l (.relay i) (.off w) (by intro t; cases t))
    exact ⟨a, rails (t + 1) a⟩

/-- When the flag is in the middle the circuit accepts the two pictures. -/
theorem middle_accepts (h : (σ .flag : Option Bool) = none) :
    Accepts K (bits σ false) (bits σ true) := by
  let top : Fin (4 * g + 1) := ⟨4 * g, by omega⟩
  have r : σ (.relay top) = true := by
    exact yes fun q => absurd ⟨h, q, rfl⟩ (l .flag (.relay top) (by intro t; cases t))
  have := (claims_true l (lev (thing K top).1)).1 top (Nat.le_refl _) r
  rw [thing_top rfl] at this
  have e : pair (bits σ false) (bits σ true) = bits σ := by funext s; cases s <;> rfl
  unfold Accepts; rw [e]; exact this

end

/-! ### Claims can always be taken back

Claims are ranked so that a claim is only needed by claims of higher rank. The highest one can
always be taken back. -/

/-- Gate balls and relays stand for claims. -/
def Claim : Ball n g → Prop
  | .on _ => True
  | .off _ => True
  | .relay _ => True
  | _ => False

/-- The ball claims something at this station. -/
def Busy : (b : Ball n g) → Place b → Prop
  | .on _, p => p = true
  | .off _, p => p ≠ none
  | .relay _, p => p = true
  | _, _ => False

/-- The same state with all claims taken back. -/
def calm (σ : (machine K).State) : (machine K).State
  | .bit s i => σ (.bit s i)
  | .lock s i => σ (.lock s i)
  | .flag => σ .flag
  | .on _ => false
  | .off _ => none
  | .relay _ => false

def rank (K : Circuit n g) : Ball n g → Nat
  | .on w => (w.1 + 1) * (4 * g + 2)
  | .off w => (w.1 + 1) * (4 * g + 2)
  | .relay i => lev (thing K i).1 * (4 * g + 2) + 1 + i.1
  | _ => 0

theorem rank_use {w : Fin g} {k : Bool} {i : Fin (4 * g + 1)}
    (h : (thing K i).1 = (K.gate w k).1) : rank K (.relay i) < (w.1 + 1) * (4 * g + 2) := by
  have a := gate_lev (K := K) w k
  have b := Nat.mul_le_mul_right (4 * g + 2) a
  have c := i.2
  show lev (thing K i).1 * (4 * g + 2) + 1 + i.1 < _
  have e : lev (thing K i).1 = lev (K.gate w k).1 := congrArg lev h
  have f := congrArg (· * (4 * g + 2)) e
  simp only at f
  have m : (w.1 + 1) * (4 * g + 2) = w.1 * (4 * g + 2) + (4 * g + 2) := Nat.succ_mul _ _
  omega

theorem not_busy_calm {σ : (machine K).State} (b : Ball n g) : ¬ Busy b (calm σ b) := by
  cases b <;> simp [Busy, calm]

theorem calm_of {σ : (machine K).State} (h : ∀ b, ¬ Busy b (σ b)) : calm σ = σ := by
  funext b
  cases b with
  | bit s i => rfl
  | lock s i => rfl
  | flag => rfl
  | on w =>
    show false = (σ (.on w) : Bool)
    have : ¬ (σ (.on w) : Bool) = true := h (.on w)
    revert this; generalize (σ (.on w) : Bool) = x; cases x <;> simp
  | off w =>
    show none = (σ (.off w) : Option Bool)
    have : ¬ (σ (.off w) : Option Bool) ≠ none := h (.off w)
    exact (Classical.not_not.mp this).symm
  | relay w =>
    show false = (σ (.relay w) : Bool)
    have : ¬ (σ (.relay w) : Bool) = true := h (.relay w)
    revert this; generalize (σ (.relay w) : Bool) = x; cases x <;> simp

/-- An idle claim ball clashes with nothing on its own account. -/
theorem idle_first {b c : Ball n g} {p : Place b} {q : Place c} (h : clash K b p c q)
    (d : Claim b) : Busy b p := by
  cases b with
  | bit s i => exact d.elim
  | lock s i => exact d.elim
  | flag => exact d.elim
  | on w => cases c <;> first | exact h.elim | exact h.1
  | off w =>
    cases c <;> first | exact h.elim | skip
    obtain ⟨_, k, e, _⟩ := h
    show p ≠ none
    rw [e]; simp
  | relay i => cases c <;> first | exact h.elim | exact h.1

/-- An idle claim ball is in the way only of claims of higher rank and of the flag in the middle. -/
theorem idle_second {σ : (machine K).State} {b c : Ball n g} {q : Place c}
    (h : clash K b (σ b) c q) (d : Claim c) (nq : ¬ Busy c q)
    (f : (σ .flag : Option Bool) ≠ none) : Busy b (σ b) ∧ rank K c < rank K b := by
  cases c with
  | bit s i => exact d.elim
  | lock s i => exact d.elim
  | flag => exact d.elim
  | on w =>
    cases b <;> first | exact h.elim | skip
    rename_i i
    obtain ⟨h1, _, _, h4⟩ := h
    refine ⟨h1, ?_⟩
    show (w.1 + 1) * (4 * g + 2) < lev (thing K i).1 * (4 * g + 2) + 1 + i.1
    rw [h4]; show _ < (w.1 + 1) * (4 * g + 2) + 1 + i.1; omega
  | off w =>
    cases b <;> first | exact h.elim | skip
    rename_i i
    obtain ⟨h1, _, _, h4⟩ := h
    refine ⟨h1, ?_⟩
    show (w.1 + 1) * (4 * g + 2) < lev (thing K i).1 * (4 * g + 2) + 1 + i.1
    rw [h4]; show _ < (w.1 + 1) * (4 * g + 2) + 1 + i.1; omega
  | relay j =>
    cases b with
    | bit s i => exact h.elim
    | lock s i => exact h.elim
    | flag => exact absurd h.1 f
    | on w =>
      obtain ⟨h1, _, k, e⟩ := h
      exact ⟨h1, rank_use (k := k) (by rw [e, thing_on])⟩
    | off w =>
      obtain ⟨_, k, e, e'⟩ := h
      refine ⟨?_, rank_use (k := k) (by rw [e', thing_off]; rfl)⟩
      show (σ (.off w) : Option Bool) ≠ none
      rw [e]; simp
    | relay i =>
      obtain ⟨h1, _, e⟩ := h
      refine ⟨h1, ?_⟩
      have := prev_lt e
      show lev (thing K j).1 * (4 * g + 2) + 1 + j.1 < lev (thing K i).1 * (4 * g + 2) + 1 + i.1
      rw [prev_lit e]; omega

/-- All claim balls. -/
def claims (n g : Nat) : List (Ball n g) :=
  (numbers g).map .on ++ ((numbers g).map .off ++ (numbers (4 * g + 1)).map .relay)

theorem claims_length : (claims n g).length = 6 * g + 1 := by
  simp [claims, numbers_length]; omega

theorem busy_mem {b : Ball n g} {p : Place b} (h : Busy b p) : b ∈ claims n g ∧ Claim b := by
  cases b <;> first
    | exact h.elim
    | exact ⟨by simp [claims, numbers_mem], trivial⟩

theorem highest {A : Type} (L : List A) (P : A → Prop) (r : A → Nat) :
    (∃ b, b ∈ L ∧ P b) → ∃ b, b ∈ L ∧ P b ∧ ∀ c, c ∈ L → P c → r c ≤ r b := by
  induction L with
  | nil => intro ⟨b, h, _⟩; cases h
  | cons a L ih =>
    intro ⟨b, hb, pb⟩
    by_cases h : ∃ b, b ∈ L ∧ P b
    · obtain ⟨m, hm, pm, best⟩ := ih h
      by_cases better : P a ∧ r m < r a
      · refine ⟨a, List.mem_cons_self _ _, better.1, fun c hc pc => ?_⟩
        rcases List.mem_cons.mp hc with e | hc
        · rw [e]; exact Nat.le_refl _
        · have := best c hc pc; omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, pm, fun c hc pc => ?_⟩
        rcases List.mem_cons.mp hc with e | hc
        · subst e
          exact Nat.le_of_not_lt fun x => better ⟨pc, x⟩
        · exact best c hc pc
    · have e : b = a := by
        rcases List.mem_cons.mp hb with e | hb
        · exact e
        · exact absurd ⟨b, hb, pb⟩ h
      subst e
      refine ⟨b, List.mem_cons_self _ _, pb, fun c hc pc => ?_⟩
      rcases List.mem_cons.mp hc with e | hc
      · rw [e]; exact Nat.le_refl _
      · exact absurd ⟨c, hc, pc⟩ h

theorem fewer {A : Type} (L : List A) (p q : A → Bool) (le : ∀ x, q x = true → p x = true) :
    (L.filter q).length ≤ (L.filter p).length ∧
      ∀ b, b ∈ L → p b = true → q b = false → (L.filter q).length < (L.filter p).length := by
  induction L with
  | nil => exact ⟨Nat.le_refl _, fun b h => by cases h⟩
  | cons a L ih =>
    obtain ⟨i1, i2⟩ := ih
    constructor
    · by_cases qa : q a = true
      · rw [List.filter_cons_of_pos qa, List.filter_cons_of_pos (le a qa)]
        simpa using i1
      · rw [List.filter_cons_of_neg qa]
        by_cases pa : p a = true
        · rw [List.filter_cons_of_pos pa, List.length_cons]; omega
        · rw [List.filter_cons_of_neg pa]; exact i1
    · intro b hb pb qb
      by_cases qa : q a = true
      · rw [List.filter_cons_of_pos qa, List.filter_cons_of_pos (le a qa)]
        rcases List.mem_cons.mp hb with e | hb
        · rw [← e, qb] at qa; cases qa
        · simpa using i2 b hb pb qb
      · rw [List.filter_cons_of_neg qa]
        by_cases pa : p a = true
        · rw [List.filter_cons_of_pos pa, List.length_cons]; omega
        · rw [List.filter_cons_of_neg pa]
          rcases List.mem_cons.mp hb with e | hb
          · rw [e] at pb; exact absurd pb pa
          · exact i2 b hb pb qb

open Classical in
/-- **All claims can be taken back** in at most one move per claim ball, unless the flag is in the
middle. -/
theorem calm_down : ∀ (t : Nat) (σ : (machine K).State), (machine K).Legal σ →
    (σ .flag : Option Bool) ≠ none →
    ((claims n g).filter fun b => decide (Busy b (σ b))).length ≤ t →
    ∃ h, h ≤ t ∧ (machine K).Play (pass K) σ [] h (calm σ) := by
  intro t
  induction t with
  | zero =>
    intro σ l f c
    have : ∀ b, ¬ Busy b (σ b) := fun b h => by
      have m : b ∈ (claims n g).filter fun b => decide (Busy b (σ b)) :=
        List.mem_filter.mpr ⟨(busy_mem h).1, decide_eq_true h⟩
      have := List.length_pos_of_mem m
      omega
    rw [calm_of this]
    exact ⟨0, Nat.le_refl _, .rest l⟩
  | succ t ih =>
    intro σ l f c
    by_cases any : ∃ b, b ∈ claims n g ∧ Busy b (σ b)
    · obtain ⟨b, hb, bb, best⟩ := highest (claims n g) (fun b => Busy b (σ b)) (rank K) any
      have cb := (busy_mem bb).2
      let τ : (machine K).State := fun c => if c = b then calm σ c else σ c
      have τb : τ b = calm σ b := by simp [τ]
      have τo : ∀ c, c ≠ b → τ c = σ c := fun c h => by simp [τ, h]
      have lτ : (machine K).Legal τ := by
        intro d e ne h
        by_cases x : d = b
        · subst x
          rw [τb] at h
          exact not_busy_calm d (idle_first h cb)
        · rw [τo d x] at h
          by_cases y : e = b
          · subst y
            rw [τb] at h
            obtain ⟨h1, h2⟩ := idle_second h cb (not_busy_calm e) f
            have := best d (busy_mem h1).1 h1
            omega
          · rw [τo e y] at h
            exact l d e ne h
      have sm : calm τ = calm σ := by
        funext c
        have flat : ∀ c, ¬ Claim c → τ c = σ c := fun c h => τo c fun e => h (e ▸ cb)
        cases c with
        | bit s i => exact flat (.bit s i) id
        | lock s i => exact flat (.lock s i) id
        | flag => exact flat .flag id
        | on w => rfl
        | off w => rfl
        | relay i => rfl
      have fτ : (τ .flag : Option Bool) ≠ none := by
        rw [τo .flag (fun e => by rw [← e] at cb; exact cb)]; exact f
      have less := (fewer (claims n g) (fun b => decide (Busy b (σ b)))
        (fun b => decide (Busy b (τ b))) (fun c h => by
          have h := of_decide_eq_true h
          by_cases x : c = b
          · subst x; rw [τb] at h; exact absurd h (not_busy_calm c)
          · rw [τo c x] at h; exact decide_eq_true h)).2 b hb (decide_eq_true bb)
          (decide_eq_false (by rw [τb]; exact not_busy_calm b))
      obtain ⟨h, hh, p⟩ := ih τ lτ fτ (by omega)
      rw [sm] at p
      have tr : (machine K).track b (σ b) (τ b) := by
        rw [τb]
        cases b with
        | bit s i => exact cb.elim
        | lock s i => exact cb.elim
        | flag => exact cb.elim
        | on w =>
          show (σ (.on w) : Bool) ≠ false
          rw [show (σ (.on w) : Bool) = true from bb]; simp
        | off w => exact ⟨bb, .inr rfl⟩
        | relay i =>
          show (σ (.relay i) : Bool) ≠ false
          rw [show (σ (.relay i) : Bool) = true from bb]; simp
      have lab : pass K b (σ b) (τ b) = none := by
        cases b <;> first | exact cb.elim | rfl
      exact ⟨h + 1, by omega, .hidden ⟨l, lτ, τo, tr⟩ lab p⟩
    · have : ∀ b, ¬ Busy b (σ b) := fun b h => any ⟨b, (busy_mem h).1, h⟩
      rw [calm_of this]
      exact ⟨0, Nat.zero_le _, .rest l⟩

theorem calm_play {σ : (machine K).State} (l : (machine K).Legal σ)
    (f : (σ .flag : Option Bool) ≠ none) :
    ∃ h, h ≤ 6 * g + 1 ∧ (machine K).Play (pass K) σ [] h (calm σ) := by
  exact calm_down _ σ l f (Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_of_eq claims_length))

/-! ### The covered picture can be rewritten -/

/-- A state without claims. -/
def quiet (K : Circuit n g) (b : Bool → Fin n → Option Bool) (k : Bool → Fin n → Bool)
    (f : Bool) : (machine K).State
  | .bit s i => b s i
  | .lock s i => k s i
  | .flag => some f
  | .on _ => false
  | .off _ => none
  | .relay _ => false

theorem quiet_legal {b : Bool → Fin n → Option Bool} {k : Bool → Fin n → Bool} {f : Bool}
    (h1 : ∀ s i, k s i = true → b s i ≠ none)
    (h2 : ∀ s (i j : Fin n), j.1 = i.1 + 1 → k s i = true → k s j = true)
    (h3 : ∀ i, k f i = true) : (machine K).Legal (quiet K b k f) := by
  intro c d _ h
  cases c with
  | bit s i => exact h.elim
  | lock s i =>
    cases d with
    | bit t j => obtain ⟨a, b, rfl, rfl⟩ := h; exact h1 _ _ a b
    | lock t j =>
      obtain ⟨a, b, rfl, e⟩ := h
      have : k t j = false := b
      rw [h2 _ _ _ e a] at this; cases this
    | flag => exact h
    | on w => exact h
    | off w => exact h
    | relay i => exact h
  | flag =>
    cases d with
    | lock s i =>
      obtain ⟨a, _, c⟩ := h
      have : s = f := by
        have c : some f ≠ some (!s) := c
        cases s <;> cases f <;> simp_all
      subst this
      have a : k s i = false := a
      rw [h3] at a; cases a
    | relay i => cases h.1
    | bit s i => exact h
    | flag => exact h
    | on w => exact h
    | off w => exact h
  | on w => cases d <;> first | exact h.elim | cases h.1
  | off w => cases d <;> first | exact h.elim | (obtain ⟨_, k, e, _⟩ := h; cases e)
  | relay w => cases d <;> first | exact h.elim | cases h.1

/-- The covered picture is unlocked and all its balls are in the middle. -/
def opened (K : Circuit n g) (s : Bool) (p : Pic n) : (machine K).State :=
  quiet K (fun u i => if u = s then some (p i) else none) (fun u _ => decide (u = s)) s

theorem open_up {σ : (machine K).State} (l : (machine K).Legal σ) {s : Bool}
    (f : (σ .flag : Option Bool) = some s) :
    ∃ h, h ≤ 2 * n ∧ (machine K).Play (pass K) (calm σ) [] h (opened K s (bits σ s)) := by
  have fs : (σ .flag : Option Bool) ≠ some (!s) := by
    rw [f]; intro e
    have e : some s = some (!s) := e
    cases s <;> simp at e
  have lk : ∀ i, σ (.lock s i) = true := locked l fs
  have known : ∀ i, σ (.bit s i) = some (bits σ s i) := bit_known l fs
  let b : Bool → Fin n → Option Bool := fun u i => σ (.bit u i)
  let k : Bool → Fin n → Bool := fun u i => σ (.lock u i)
  have h1 : ∀ u i, k u i = true → b u i ≠ none := fun u i a e =>
    l (.lock u i) (.bit u i) (by intro t; cases t) ⟨a, e, rfl, rfl⟩
  have h2 : ∀ u (i j : Fin n), j.1 = i.1 + 1 → k u i = true → k u j = true :=
    fun u i j e a => lock_next l e a
  -- first the locks, from the first to the last
  let k' : Nat → Bool → Fin n → Bool := fun t u i => if u = s then true else
    if i.1 < t then false else k u i
  have first := Machine.row (M := machine K) (S := pass K) (fun t => quiet K b (k' t) s) n
    (fun t _ => quiet_legal
      (fun u i a => by
        by_cases x : u = s
        · subst x; exact h1 u i (lk i)
        · simp only [k', x, if_false] at a
          split at a
          · cases a
          · exact h1 u i a)
      (fun u i j e a => by
        by_cases x : u = s
        · simp only [k', x, if_true]
        · simp only [k', x, if_false] at a ⊢
          split at a
          · cases a
          next y =>
            rw [if_neg (by omega)]
            exact h2 u i j e a)
      (fun i => by simp [k']))
    (fun t ht => by
      have other : ∀ u (i : Fin n), (u = s ∨ i ≠ ⟨t, ht⟩) → k' (t + 1) u i = k' t u i := by
        intro u i h
        by_cases x : u = s
        · simp only [k', x, if_true]
        · have y := h.resolve_left x
          have y : i.1 ≠ t := fun e => y (Fin.ext e)
          simp only [k', x, if_false]
          by_cases z : i.1 < t
          · rw [if_pos z, if_pos (by omega)]
          · rw [if_neg z, if_neg (by omega)]
      by_cases q : k' t (!s) ⟨t, ht⟩ = k' (t + 1) (!s) ⟨t, ht⟩
      · left
        have : k' t = k' (t + 1) := by
          funext u i
          by_cases x : u = s ∨ i ≠ ⟨t, ht⟩
          · exact (other u i x).symm
          · have x1 : u = !s := by
              have : ¬ u = s := fun e => x (.inl e)
              cases u <;> cases s <;> simp_all
            have x2 : i = ⟨t, ht⟩ := Classical.not_not.mp fun e => x (.inr e)
            rw [x1, x2]; exact q
        show quiet K b (k' t) s = quiet K b (k' (t + 1)) s
        rw [this]
      · right
        refine ⟨Ball.lock (!s) ⟨t, ht⟩, fun c nc => ?_, q, rfl⟩
        cases c with
        | lock u i =>
          refine other u i ?_
          by_cases x : u = s
          · exact .inl x
          · right; intro e; apply nc
            have : u = !s := by cases u <;> cases s <;> simp_all
            rw [this, e]
        | bit u i => rfl
        | flag => rfl
        | on w => rfl
        | off w => rfl
        | relay i => rfl)
  -- then the bits
  let b' : Nat → Bool → Fin n → Option Bool := fun t u i => if u = s then some (bits σ s i) else
    if i.1 < t then none else b u i
  have second := Machine.row (M := machine K) (S := pass K)
    (fun t => quiet K (b' t) (fun u _ => decide (u = s)) s) n
    (fun t _ => quiet_legal
      (fun u i a => by
        have : u = s := of_decide_eq_true a
        simp [b', this])
      (fun u i j _ a => a)
      (fun i => by simp))
    (fun t ht => by
      have other : ∀ u (i : Fin n), (u = s ∨ i ≠ ⟨t, ht⟩) → b' (t + 1) u i = b' t u i := by
        intro u i h
        by_cases x : u = s
        · simp only [b', x, if_true]
        · have y := h.resolve_left x
          have y : i.1 ≠ t := fun e => y (Fin.ext e)
          simp only [b', x, if_false]
          by_cases z : i.1 < t
          · rw [if_pos z, if_pos (by omega)]
          · rw [if_neg z, if_neg (by omega)]
      by_cases q : b' t (!s) ⟨t, ht⟩ = b' (t + 1) (!s) ⟨t, ht⟩
      · left
        have : b' t = b' (t + 1) := by
          funext u i
          by_cases x : u = s ∨ i ≠ ⟨t, ht⟩
          · exact (other u i x).symm
          · have x1 : u = !s := by
              have : ¬ u = s := fun e => x (.inl e)
              cases u <;> cases s <;> simp_all
            have x2 : i = ⟨t, ht⟩ := Classical.not_not.mp fun e => x (.inr e)
            rw [x1, x2]; exact q
        show quiet K (b' t) _ s = quiet K (b' (t + 1)) _ s
        rw [this]
      · right
        refine ⟨Ball.bit (!s) ⟨t, ht⟩, fun c nc => ?_, ⟨q, .inr ?_⟩, rfl⟩
        · cases c with
          | bit u i =>
            refine other u i ?_
            by_cases x : u = s
            · exact .inl x
            · right; intro e; apply nc
              have : u = !s := by cases u <;> cases s <;> simp_all
              rw [this, e]
          | lock u i => rfl
          | flag => rfl
          | on w => rfl
          | off w => rfl
          | relay i => rfl
        · show b' (t + 1) (!s) ⟨t, ht⟩ = none
          have : ¬ (!s) = s := by cases s <;> simp
          simp [b', this])
  have e0 : quiet K b (k' 0) s = calm σ := by
    funext c
    cases c with
    | bit u i => rfl
    | lock u i =>
      show k' 0 u i = k u i
      by_cases x : u = s
      · subst x; simp only [k', if_true]; exact (lk i).symm
      · simp [k', x]
    | flag => exact f.symm
    | on w => rfl
    | off w => rfl
    | relay i => rfl
  have e1 : k' n = fun u _ => decide (u = s) := by
    funext u i
    by_cases x : u = s
    · simp [k', x]
    · simp [k', x, i.2]
  have e2 : b' 0 = b := by
    funext u i
    by_cases x : u = s
    · subst x; simp only [b', if_true]; exact (known i).symm
    · simp [b', x]
  have e3 : b' n = fun u i => if u = s then some (bits σ s i) else none := by
    funext u i
    by_cases x : u = s
    · simp [b', x]
    · simp [b', x, i.2]
  simp only [e0, e1] at first
  simp only [e2, e3] at second
  obtain ⟨h, hh, p⟩ := first
  obtain ⟨h', hh', p'⟩ := second
  exact ⟨h + h', by omega, by simpa using p.trans p'⟩

end
end Whole
end MarbleLogic
