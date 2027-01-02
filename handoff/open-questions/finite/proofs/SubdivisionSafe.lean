-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Inserting stations between the old ones never separates two stacks of tracks

A mechanism is a graph whose stations have heights. An `up` joint raises the height by one.
A record is a list of commands. `up` and `down` move along a joint. `peekUp` and `peekDown`
stay in place and only test that such a joint is there. They model a short excursion into a
widened band that returns before the next old height.

A track is a path whose start and goal are its two ends. The main theorem compares any family
of mechanisms with a track. If every ordinary record solved by all members of the family also
solves the track, then the same holds for records with peeks, and it holds for the graphs in
which every band has been cut into `w j` shorter steps, for every positive choice of `w`.
-/

namespace SubdivisionSafe

universe u v

inductive Cmd where
  | up | down | peekUp | peekDown

structure Mech (V : Type u) where
  up : V → V → Prop
  level : V → Nat
  rise : ∀ a b, up a b → level b = level a + 1
  start : V
  goal : V

def Step {V : Type u} (M : Mech V) : Cmd → V → V → Prop
  | .up, a, b => M.up a b
  | .down, a, b => M.up b a
  | .peekUp, a, b => a = b ∧ ∃ c, M.up a c
  | .peekDown, a, b => a = b ∧ ∃ c, M.up c a

inductive Run {V : Type u} (M : Mech V) : V → List Cmd → V → Prop where
  | nil (a) : Run M a [] a
  | cons {a b d c t} : Step M c a b → Run M b t d → Run M a (c :: t) d

/-- The record leads from the start to the goal. -/
def Solves {V : Type u} (M : Mech V) (W : List Cmd) : Prop := Run M M.start W M.goal

/-- An ordinary record has no peeks. -/
def Plain (W : List Cmd) : Prop := ∀ c, c ∈ W → c = .up ∨ c = .down

/-- A track: stations `0, …, last` in a row, neighbors differ in height by one. -/
structure Path where
  last : Nat
  height : Nat → Nat
  unit : ∀ i, i < last → height (i+1) = height i + 1 ∨ height i = height (i+1) + 1

def Path.mech (T : Path) : Mech Nat where
  up i j := i ≤ T.last ∧ j ≤ T.last ∧ (j = i+1 ∨ i = j+1) ∧ T.height j = T.height i + 1
  level := T.height
  rise := fun _ _ h => h.2.2.2
  start := 0
  goal := T.last

/-! ## Cutting every band into shorter steps -/

/-- Old stations, and the `k`-th new station on the joint from `a` up to `b`. -/
inductive Place (V : Type u) where
  | station (v : V)
  | inside (a b : V) (k : Nat)

inductive SubUp {V : Type u} (M : Mech V) (w : Nat → Nat) : Place V → Place V → Prop where
  | cross {a b} : M.up a b → w (M.level a) = 1 → SubUp M w (.station a) (.station b)
  | enter {a b} : M.up a b → 1 < w (M.level a) → SubUp M w (.station a) (.inside a b 1)
  | inner {a b k} : M.up a b → 0 < k → k + 1 < w (M.level a) →
      SubUp M w (.inside a b k) (.inside a b (k+1))
  | leave {a b k} : M.up a b → 0 < k → k + 1 = w (M.level a) →
      SubUp M w (.inside a b k) (.station b)

def offset (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => offset w j + w j

/-- The band between the old heights `j` and `j+1` becomes `w j` steps in every mechanism. -/
def Sub {V : Type u} (M : Mech V) (w : Nat → Nat) : Mech (Place V) where
  up := SubUp M w
  level
    | .station v => offset w (M.level v)
    | .inside a _ k => offset w (M.level a) + k
  rise := by
    intro a b h
    cases h with
    | cross h e => simp [M.rise _ _ h, offset, e]
    | enter h e => rfl
    | inner h p e => simp [Nat.add_assoc]
    | leave h p e => simp [M.rise _ _ h, offset, ← e, Nat.add_assoc]
  start := .station M.start
  goal := .station M.goal

/-! ## Runs -/

section runs
variable {V : Type u} {M : Mech V}

theorem Run.append {a b d : V} {s t} (h : Run M a s b) (k : Run M b t d) :
    Run M a (s ++ t) d := by
  induction h with
  | nil => exact k
  | cons e _ ih => exact .cons e (ih k)

theorem run_split {a d : V} {s t} (h : Run M a (s ++ t) d) :
    ∃ b, Run M a s b ∧ Run M b t d := by
  induction s generalizing a with
  | nil => exact ⟨a, .nil a, h⟩
  | cons c s ih =>
    cases h with
    | cons e r =>
      obtain ⟨b, p, q⟩ := ih r
      exact ⟨b, .cons e p, q⟩

theorem run_one {a b : V} {c} (h : Step M c a b) : Run M a [c] b := .cons h (.nil b)

theorem run_one_inv {a b : V} {c} (h : Run M a [c] b) : Step M c a b := by
  cases h with
  | cons e r => cases r; exact e

def turn : Cmd → Cmd
  | .up => .down
  | .down => .up
  | c => c

/-- The record read backward. -/
def back : List Cmd → List Cmd
  | [] => []
  | c :: t => back t ++ [turn c]

theorem step_turn {a b : V} {c} (h : Step M c a b) : Step M (turn c) b a := by
  cases c with
  | up => exact h
  | down => exact h
  | peekUp => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩
  | peekDown => obtain ⟨rfl, h⟩ := h; exact ⟨rfl, h⟩

theorem run_back {a b : V} {s} (h : Run M a s b) : Run M b (back s) a := by
  induction h with
  | nil a => exact .nil a
  | cons e _ ih => exact ih.append (run_one (step_turn e))

theorem turn_turn (c : Cmd) : turn (turn c) = c := by cases c <;> rfl

theorem back_append (s t : List Cmd) : back (s ++ t) = back t ++ back s := by
  induction s with
  | nil => simp [back]
  | cons c s ih => simp [back, ih]

theorem back_back (s : List Cmd) : back (back s) = s := by
  induction s with
  | nil => rfl
  | cons c s ih => simp [back, back_append, ih, turn_turn]

theorem plain_append {s t} (h : Plain s) (k : Plain t) : Plain (s ++ t) := by
  intro c m
  cases List.mem_append.1 m with
  | inl m => exact h c m
  | inr m => exact k c m

theorem plain_back {s} (h : Plain s) : Plain (back s) := by
  induction s with
  | nil => exact h
  | cons c s ih =>
    refine plain_append (ih fun d m => h d (List.mem_cons_of_mem _ m)) ?_
    intro d m
    have e : d = turn c := by simpa using m
    subst e
    cases h c (List.mem_cons_self _ _) with
    | inl e => subst e; exact .inr rfl
    | inr e => subst e; exact .inl rfl

theorem plain_one {c : Cmd} (h : c = .up ∨ c = .down) : Plain [c] := by
  intro d m
  have e : d = c := by simpa using m
  subst e; exact h

/-- The height after a command depends only on the height before it. -/
theorem step_level {V' : Type v} {M' : Mech V'} {a b : V} {a' b' : V'} {c}
    (h : Step M c a b) (k : Step M' c a' b') (e : M.level a = M'.level a') :
    M.level b = M'.level b' := by
  cases c with
  | up => have := M.rise _ _ h; have := M'.rise _ _ k; omega
  | down => have := M.rise _ _ h; have := M'.rise _ _ k; omega
  | peekUp => obtain ⟨rfl, _⟩ := h; obtain ⟨rfl, _⟩ := k; exact e
  | peekDown => obtain ⟨rfl, _⟩ := h; obtain ⟨rfl, _⟩ := k; exact e

theorem run_level {V' : Type v} {M' : Mech V'} {a b : V} {a' b' : V'} {s}
    (h : Run M a s b) (k : Run M' a' s b') (e : M.level a = M'.level a') :
    M.level b = M'.level b' := by
  induction h generalizing a' with
  | nil => cases k; exact e
  | cons p _ ih =>
    cases k with
    | cons q r => exact ih r (step_level p q e)

end runs

/-! ## Runs on a track -/

section track
variable {T : Path}

theorem step_le {i j c} (h : Step T.mech c i j) (b : i ≤ T.last) : j ≤ T.last := by
  cases c with
  | up => exact h.2.1
  | down => exact h.1
  | peekUp => exact h.1 ▸ b
  | peekDown => exact h.1 ▸ b

theorem run_le {i j s} (h : Run T.mech i s j) (b : i ≤ T.last) : j ≤ T.last := by
  induction h with
  | nil => exact b
  | cons e _ ih => exact ih (step_le e b)

theorem step_near {i j c} (h : Step T.mech c i j) : i ≤ j + 1 ∧ j ≤ i + 1 := by
  cases c with
  | up => have := h.2.2.1; omega
  | down => have := h.2.2.1; omega
  | peekUp => have := h.1; omega
  | peekDown => have := h.1; omega

/-- Two runs of one record on a track cannot pass through each other, so the lower of the two
positions is again a run. -/
theorem step_min {i j i' j' c} (h : Step T.mech c i j) (k : Step T.mech c i' j') :
    Step T.mech c (min i i') (min j j') := by
  have key : ∀ {i j i' j' : Nat}, T.mech.up i j → T.mech.up i' j' → i < i' → j' < j → False := by
    intro i j i' j' h k p q
    obtain ⟨_, _, a, x⟩ := h
    obtain ⟨_, _, b, y⟩ := k
    have e1 : i' = j := by omega
    have e2 : j' = i := by omega
    rw [e1, e2] at y
    omega
  have both : ∀ {i j i' j' : Nat}, T.mech.up i j → T.mech.up i' j' →
      T.mech.up (min i i') (min j j') := by
    intro i j i' j' h k
    rcases Nat.lt_trichotomy i i' with p | p | p
    · have q : j ≤ j' := Nat.le_of_not_lt fun q => key h k p q
      rw [Nat.min_eq_left (Nat.le_of_lt p), Nat.min_eq_left q]; exact h
    · subst p
      rw [Nat.min_self]
      rcases Nat.le_total j j' with q | q
      · rw [Nat.min_eq_left q]; exact h
      · rw [Nat.min_eq_right q]; exact k
    · have q : j' ≤ j := Nat.le_of_not_lt fun q => key k h p q
      rw [Nat.min_eq_right (Nat.le_of_lt p), Nat.min_eq_right q]; exact k
  cases c with
  | up => exact both h k
  | down => exact both h k
  | peekUp =>
    obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, k⟩ := k
    refine ⟨rfl, ?_⟩
    rcases Nat.le_total i i' with q | q
    · rw [Nat.min_eq_left q]; exact h
    · rw [Nat.min_eq_right q]; exact k
  | peekDown =>
    obtain ⟨rfl, h⟩ := h; obtain ⟨rfl, k⟩ := k
    refine ⟨rfl, ?_⟩
    rcases Nat.le_total i i' with q | q
    · rw [Nat.min_eq_left q]; exact h
    · rw [Nat.min_eq_right q]; exact k

theorem run_min {i j i' j' s} (h : Run T.mech i s j) (k : Run T.mech i' s j') :
    Run T.mech (min i i') s (min j j') := by
  induction h generalizing i' with
  | nil => cases k; exact .nil _
  | cons e _ ih =>
    cases k with
    | cons f r => exact .cons (step_min e f) (ih r)

end track

/-! ## Least and greatest elements -/

theorem exists_least (P : Nat → Prop) (h : ∃ n, P n) : ∃ m, P m ∧ ∀ j, P j → m ≤ j := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ j, j < n ∧ P j
    · obtain ⟨j, l, p⟩ := q; exact ih j l p
    · exact ⟨n, hn, fun j p => Nat.le_of_not_lt fun l => q ⟨j, l, p⟩⟩

theorem exists_greatest (P : Nat → Prop) (n : Nat) (b : ∀ j, P j → j ≤ n) (h : ∃ m, P m) :
    ∃ m, P m ∧ ∀ j, P j → j ≤ m := by
  obtain ⟨m, p, q⟩ := exists_least (fun k => ∃ m, P m ∧ k = n - m)
    (by obtain ⟨m, hm⟩ := h; exact ⟨n - m, m, hm, rfl⟩)
  obtain ⟨m, hm, rfl⟩ := p
  refine ⟨m, hm, fun j pj => ?_⟩
  have := q (n - j) ⟨j, pj, rfl⟩
  have := b j pj
  have := b m hm
  omega

/-! ## The map -/

section map
variable {V : Type u} (J : Mech V) (T : Path)

/-- Reachable from the start by ordinary commands. -/
def Conn (v : V) : Prop := ∃ Q, Plain Q ∧ Run J J.start Q v

variable {J T}

theorem conn_step {a b : V} {c} (h : Conn J a) (p : c = .up ∨ c = .down) (e : Step J c a b) :
    Conn J b := by
  obtain ⟨Q, q, r⟩ := h
  exact ⟨Q ++ [c], plain_append q (plain_one p), r.append (run_one e)⟩

variable (J T)

/-- The two marked pairs: start with first station, goal with last station. -/
def Mark (x : V) (i : Nat) : Prop := (x = J.start ∧ i = 0) ∨ (x = J.goal ∧ i = T.last)

/-- Some ordinary record from a marked station to `v` has least endpoint `m` on the track. -/
def Exact (v : V) (m : Nat) : Prop :=
  ∃ x i Q, Mark J T x i ∧ Plain Q ∧ Run J x Q v ∧ Run T.mech i Q m ∧
    ∀ j, Run T.mech i Q j → m ≤ j

variable {J T}
variable (inc : ∀ W, Plain W → Solves J W → Solves T.mech W) (alive : Conn J J.goal)
include inc

theorem reaches {x : V} {i : Nat} {Q v} (mark : Mark J T x i) (alive : Conn J J.goal)
    (cv : Conn J v) (q : Plain Q) (r : Run J x Q v) : ∃ j, Run T.mech i Q j := by
  rcases mark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨A, a, ra⟩ := alive
    have s := inc (Q ++ (back Q ++ A)) (plain_append q (plain_append (plain_back q) a))
      (r.append ((run_back r).append ra))
    obtain ⟨j, h, _⟩ := run_split s
    exact ⟨j, h⟩
  · obtain ⟨B, b, rb⟩ := cv
    have s := inc (B ++ back Q) (plain_append b (plain_back q)) (rb.append (run_back r))
    obtain ⟨j, _, h⟩ := run_split s
    have h := run_back h
    rw [back_back] at h
    exact ⟨j, h⟩

theorem exact_step {a b : V} {c m} (alive : Conn J J.goal) (ca : Conn J a)
    (p : c = .up ∨ c = .down) (e : Step J c a b) (h : Exact J T a m) :
    ∃ m', Exact J T b m' ∧ m ≤ m' + 1 := by
  obtain ⟨x, i, Q, mark, q, r, _, low⟩ := h
  have q' := plain_append q (plain_one p)
  have r' := r.append (run_one e)
  obtain ⟨m', h', low'⟩ := exists_least _ (reaches inc mark alive (conn_step ca p e) q' r')
  refine ⟨m', ⟨x, i, _, mark, q', r', h', low'⟩, ?_⟩
  obtain ⟨j, h1, h2⟩ := run_split h'
  have := low j h1
  have := (step_near (run_one_inv h2)).1
  omega

omit inc in
theorem exact_le {a : V} {m} (h : Exact J T a m) : m ≤ T.last := by
  obtain ⟨x, i, Q, mark, _, _, r, _⟩ := h
  refine run_le r ?_
  rcases mark with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem exact_start {m} (alive : Conn J J.goal) (h : Exact J T J.start m) : m = 0 := by
  obtain ⟨x, i, Q, mark, q, r, _, low⟩ := h
  have cs : Conn J J.start := ⟨[], fun _ m => absurd m (List.not_mem_nil _), .nil _⟩
  have zero : Run T.mech i Q 0 := by
    rcases mark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, ha⟩ := reaches inc (.inl ⟨rfl, rfl⟩) alive cs q r
      obtain ⟨b, hb⟩ := reaches inc (.inl ⟨rfl, rfl⟩) alive cs (plain_back q) (run_back r)
      have hb := run_back hb
      rw [back_back] at hb
      have := run_min ha hb
      simpa using this
    · have s := run_back (inc _ (plain_back q) (run_back r))
      rw [back_back] at s
      exact s
  have := low 0 zero
  omega

/-- **The ordinary records already provide a map.** If every ordinary record of `J` is solved
by the track, then the reachable part of `J` maps to the track, start to start, goal to goal,
joints to joints and heights to equal heights. -/
theorem path_map (lv : J.level J.start = T.height 0) (alive : Conn J J.goal) :
    ∃ f : V → Nat, f J.start = 0 ∧ f J.goal = T.last ∧
      (∀ a, Conn J a → T.height (f a) = J.level a) ∧
      (∀ a b, Conn J a → J.up a b → T.mech.up (f a) (f b)) := by
  have gl : J.level J.goal = T.height T.last := by
    obtain ⟨A, a, ra⟩ := alive
    exact run_level ra (inc A a ra) lv
  have cs : Conn J J.start := ⟨[], fun _ m => absurd m (List.not_mem_nil _), .nil _⟩
  have top : ∀ a, ∃ m, Conn J a → Exact J T a m ∧ ∀ k, Exact J T a k → k ≤ m := by
    intro a
    by_cases c : Conn J a
    · obtain ⟨Q, q, r⟩ := c
      obtain ⟨m, h, low⟩ := exists_least _ (reaches inc (.inl ⟨rfl, rfl⟩) alive ⟨Q, q, r⟩ q r)
      obtain ⟨n, h⟩ := exists_greatest (Exact J T a) T.last (fun _ => exact_le)
        ⟨m, _, _, Q, .inl ⟨rfl, rfl⟩, q, r, h, low⟩
      exact ⟨n, fun _ => h⟩
    · exact ⟨0, fun h => absurd h c⟩
  obtain ⟨f, hf⟩ : ∃ f : V → Nat, ∀ a, Conn J a →
      Exact J T a (f a) ∧ ∀ k, Exact J T a k → k ≤ f a :=
    ⟨fun a => Classical.choose (top a), fun a => Classical.choose_spec (top a)⟩
  have level : ∀ a, Conn J a → T.height (f a) = J.level a := by
    intro a c
    obtain ⟨⟨_, _, _, mark, _, r, rm, _⟩, _⟩ := hf a c
    refine (run_level r rm ?_).symm
    rcases mark with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lv
    · exact gl
  refine ⟨f, exact_start inc alive (hf _ cs).1, ?_, level, ?_⟩
  · have g : Exact J T J.goal T.last :=
      ⟨_, _, [], .inr ⟨rfl, rfl⟩, fun _ m => absurd m (List.not_mem_nil _), .nil _, .nil _,
        fun j r => by cases r; exact Nat.le_refl _⟩
    exact Nat.le_antisymm (exact_le (hf _ alive).1) ((hf _ alive).2 _ g)
  · intro a b c e
    have cb : Conn J b := conn_step c (.inl rfl) e
    have ha := hf a c
    have hb := hf b cb
    obtain ⟨m, h1, h2⟩ := exact_step inc alive c (.inl rfl) (show Step J .up a b from e) ha.1
    obtain ⟨n, h3, h4⟩ := exact_step inc alive cb (.inr rfl) (show Step J .down b a from e) hb.1
    have h5 := hb.2 _ h1
    have h6 := ha.2 _ h3
    have la := level a c
    have lb := level b cb
    have rise := J.rise _ _ e
    have ne : f a ≠ f b := by
      intro e
      rw [← e] at lb
      omega
    exact ⟨exact_le ha.1, exact_le hb.1, by omega, by omega⟩

end map

/-! ## Several mechanisms at once -/

section joint
variable {ι : Type v} {V : ι → Type u} (S : ∀ i, Mech (V i)) (o : ι)

/-- All members move at once on each command. The height is read from member `o`. -/
def Joint : Mech (∀ i, V i) where
  up a b := ∀ i, (S i).up (a i) (b i)
  level a := (S o).level (a o)
  rise := fun _ _ h => (S o).rise _ _ (h o)
  start := fun i => (S i).start
  goal := fun i => (S i).goal

variable {S o}

theorem joint_step {a b : ∀ i, V i} {c} (h : ∀ i, Step (S i) c (a i) (b i)) :
    Step (Joint S o) c a b := by
  cases c with
  | up => exact h
  | down => exact h
  | peekUp =>
    refine ⟨funext fun i => (h i).1, fun i => Classical.choose (h i).2, fun i => ?_⟩
    exact Classical.choose_spec (h i).2
  | peekDown =>
    refine ⟨funext fun i => (h i).1, fun i => Classical.choose (h i).2, fun i => ?_⟩
    exact Classical.choose_spec (h i).2

theorem step_joint {a b : ∀ i, V i} {c} (h : Step (Joint S o) c a b) (i : ι) :
    Step (S i) c (a i) (b i) := by
  cases c with
  | up => exact h i
  | down => exact h i
  | peekUp => obtain ⟨rfl, c, h⟩ := h; exact ⟨rfl, c i, h i⟩
  | peekDown => obtain ⟨rfl, c, h⟩ := h; exact ⟨rfl, c i, h i⟩

theorem joint_run {a b : ∀ i, V i} {W} (h : ∀ i, Run (S i) (a i) W (b i)) :
    Run (Joint S o) a W b := by
  induction W generalizing a with
  | nil =>
    have e : a = b := funext fun i => by
      have k := h i
      generalize a i = x at k
      generalize b i = y at k
      cases k; rfl
    exact e ▸ .nil a
  | cons c t ih =>
    have k : ∀ i, ∃ d, Step (S i) c (a i) d ∧ Run (S i) d t (b i) := by
      intro i
      cases h i with
      | cons e r => exact ⟨_, e, r⟩
    exact .cons (joint_step fun i => (Classical.choose_spec (k i)).1)
      (ih fun i => (Classical.choose_spec (k i)).2)

theorem run_joint {a b : ∀ i, V i} {W} (h : Run (Joint S o) a W b) (i : ι) :
    Run (S i) (a i) W (b i) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (step_joint e i) ih

theorem solves_joint {W} : Solves (Joint S o) W ↔ ∀ i, Solves (S i) W :=
  ⟨fun h i => run_joint h i, fun h => joint_run h⟩

end joint

/-! ## Maps carry records, with peeks and inside widened bands -/

section carry
variable {V : Type u} {J : Mech V} {T : Path} {f : V → Nat}
variable (lev : ∀ a, Conn J a → T.height (f a) = J.level a)
variable (ed : ∀ a b, Conn J a → J.up a b → T.mech.up (f a) (f b))

include ed in
theorem carry_step {a b c} (h : Conn J a) (e : Step J c a b) :
    Step T.mech c (f a) (f b) ∧ Conn J b := by
  cases c with
  | up => exact ⟨ed a b h e, conn_step h (.inl rfl) e⟩
  | down =>
    have cb := conn_step h (.inr rfl) e
    exact ⟨ed b a cb e, cb⟩
  | peekUp => obtain ⟨rfl, d, e⟩ := e; exact ⟨⟨rfl, _, ed a d h e⟩, h⟩
  | peekDown =>
    obtain ⟨rfl, d, e⟩ := e
    exact ⟨⟨rfl, _, ed d a (conn_step h (.inr rfl) (show Step J .down a d from e)) e⟩, h⟩

include ed in
theorem carry_run {a b W} (r : Run J a W b) (h : Conn J a) :
    Run T.mech (f a) W (f b) ∧ Conn J b := by
  induction r with
  | nil => exact ⟨.nil _, h⟩
  | cons e _ ih =>
    have k := carry_step ed h e
    exact ⟨.cons k.1 (ih k.2).1, (ih k.2).2⟩

def ConnPlace (J : Mech V) : Place V → Prop
  | .station a => Conn J a
  | .inside a b _ => Conn J a ∧ Conn J b

def mapPlace (f : V → Nat) : Place V → Place Nat
  | .station a => .station (f a)
  | .inside a b k => .inside (f a) (f b) k

include lev ed in
theorem carry_up {w p q} (e : SubUp J w p q) (h : ConnPlace J p ∨ ConnPlace J q) :
    SubUp T.mech w (mapPlace f p) (mapPlace f q) ∧ ConnPlace J p ∧ ConnPlace J q := by
  have both : ∀ {a b}, J.up a b → Conn J a ∨ Conn J b → Conn J a ∧ Conn J b := by
    intro a b u h
    rcases h with h | h
    · exact ⟨h, conn_step h (.inl rfl) u⟩
    · exact ⟨conn_step h (.inr rfl) (show Step J .down b a from u), h⟩
  cases e with
  | cross u e =>
    obtain ⟨x, y⟩ := both u h
    exact ⟨.cross (ed _ _ x u) (by rw [← e, ← lev _ x]; rfl), x, y⟩
  | enter u e =>
    obtain ⟨x, y⟩ := both u (h.elim .inl fun h => .inl h.1)
    exact ⟨.enter (ed _ _ x u) (by rw [← lev _ x] at e; exact e), x, x, y⟩
  | inner u p e =>
    obtain ⟨x, y⟩ := both u (h.elim (fun h => .inl h.1) fun h => .inl h.1)
    exact ⟨.inner (ed _ _ x u) p (by rw [← lev _ x] at e; exact e), ⟨x, y⟩, x, y⟩
  | leave u p e =>
    obtain ⟨x, y⟩ := both u (h.elim (fun h => .inl h.1) .inr)
    exact ⟨.leave (ed _ _ x u) p (by rw [← lev _ x] at e; exact e), ⟨x, y⟩, y⟩

include lev ed in
theorem carry_sub_step {w c p q} (e : Step (Sub J w) c p q) (h : ConnPlace J p) :
    Step (Sub T.mech w) c (mapPlace f p) (mapPlace f q) ∧ ConnPlace J q := by
  cases c with
  | up => have k := carry_up lev ed e (.inl h); exact ⟨k.1, k.2.2⟩
  | down => have k := carry_up lev ed e (.inr h); exact ⟨k.1, k.2.1⟩
  | peekUp =>
    obtain ⟨rfl, d, e⟩ := e
    exact ⟨⟨rfl, _, (carry_up lev ed e (.inl h)).1⟩, h⟩
  | peekDown =>
    obtain ⟨rfl, d, e⟩ := e
    exact ⟨⟨rfl, _, (carry_up lev ed e (.inr h)).1⟩, h⟩

include lev ed in
theorem carry_sub {w p q W} (r : Run (Sub J w) p W q) (h : ConnPlace J p) :
    Run (Sub T.mech w) (mapPlace f p) W (mapPlace f q) := by
  induction r with
  | nil => exact .nil _
  | cons e _ ih => have k := carry_sub_step lev ed e h; exact .cons k.1 (ih k.2)

omit T in
/-- Every place on a run that starts in the reachable part has reachable ends. -/
theorem conn_sub {w p q W} (r : Run (Sub J w) p W q) (h : ConnPlace J p) : ConnPlace J q := by
  have up : ∀ {p q}, SubUp J w p q → (ConnPlace J p ∨ ConnPlace J q) →
      ConnPlace J p ∧ ConnPlace J q := by
    intro p q e h
    have both : ∀ {a b}, J.up a b → Conn J a ∨ Conn J b → Conn J a ∧ Conn J b := by
      intro a b u h
      rcases h with h | h
      · exact ⟨h, conn_step h (.inl rfl) u⟩
      · exact ⟨conn_step h (.inr rfl) (show Step J .down b a from u), h⟩
    cases e with
    | cross u e => exact both u h
    | enter u e => have k := both u (h.elim .inl fun h => .inl h.1); exact ⟨k.1, k⟩
    | inner u p e =>
      have k := both u (h.elim (fun h => .inl h.1) fun h => .inl h.1); exact ⟨k, k⟩
    | leave u p e => have k := both u (h.elim (fun h => .inl h.1) .inr); exact ⟨k, k.2⟩
  induction r with
  | nil => exact h
  | @cons _ _ _ c _ e _ ih =>
    refine ih ?_
    cases c with
    | up => exact (up e (.inl h)).2
    | down => exact (up e (.inr h)).1
    | peekUp => exact e.1 ▸ h
    | peekDown => exact e.1 ▸ h

theorem conn_run {a b W} (r : Run J a W b) (h : Conn J a) : Conn J b := by
  induction r with
  | nil => exact h
  | @cons _ _ _ c _ e _ ih =>
    refine ih ?_
    cases c with
    | up => exact conn_step h (.inl rfl) e
    | down => exact conn_step h (.inr rfl) e
    | peekUp => exact e.1 ▸ h
    | peekDown => exact e.1 ▸ h

theorem conn_start : Conn J J.start :=
  ⟨[], fun _ m => absurd m (List.not_mem_nil _), .nil _⟩

end carry

/-! ## One mechanism against one track -/

section single
variable {V : Type u} {J : Mech V} {T : Path}
variable (lv : J.level J.start = T.height 0)
variable (inc : ∀ W, Plain W → Solves J W → Solves T.mech W)
include lv inc

theorem peeks_one (W : List Cmd) (h : Solves J W) : Solves T.mech W := by
  have alive := conn_run h conn_start
  obtain ⟨f, s, g, _, ed⟩ := path_map inc lv alive
  have k := (carry_run ed h conn_start).1
  rw [s, g] at k
  exact k

theorem sub_one (w : Nat → Nat) (W : List Cmd) (h : Solves (Sub J w) W) :
    Solves (Sub T.mech w) W := by
  have alive : Conn J J.goal := conn_sub h (show ConnPlace J (.station J.start) from conn_start)
  obtain ⟨f, s, g, lev, ed⟩ := path_map inc lv alive
  have k := carry_sub lev ed h (show ConnPlace J (.station J.start) from conn_start)
  have k : Run (Sub T.mech w) (.station (f J.start)) W (.station (f J.goal)) := k
  rw [s, g] at k
  exact k

end single

/-! ## The widened joint graph follows widened members -/

section align
variable {ι : Type v} {V : ι → Type u} {S : ∀ i, Mech (V i)} {o : ι} {w : Nat → Nat}

/-- The members of a family sit at the same offset, and `P` is their common place. -/
inductive Align (S : ∀ i, Mech (V i)) (o : ι) : (∀ i, Place (V i)) → Place (∀ i, V i) → Prop where
  | station (a : ∀ i, V i) (h : ∀ i, (S i).level (a i) = (S o).level (a o)) :
      Align S o (fun i => .station (a i)) (.station a)
  | inside (a b : ∀ i, V i) (k : Nat) (h : ∀ i, (S i).level (a i) = (S o).level (a o)) :
      Align S o (fun i => .inside (a i) (b i) k) (.inside a b k)

theorem align_up {p q : ∀ i, Place (V i)} {P} (h : Align S o p P)
    (e : ∀ i, SubUp (S i) w (p i) (q i)) :
    ∃ Q, Align S o q Q ∧ SubUp (Joint S o) w P Q := by
  cases h with
  | station a lev =>
    by_cases one : w ((S o).level (a o)) = 1
    · have k : ∀ i, ∃ b, (S i).up (a i) b ∧ q i = .station b := by
        intro i
        have e := e i
        have l := lev i
        generalize q i = y at e
        cases e with
        | cross u _ => exact ⟨_, u, rfl⟩
        | enter u g => rw [l] at g; omega
      obtain ⟨b, hb⟩ : ∃ b : ∀ i, V i, ∀ i, (S i).up (a i) (b i) ∧ q i = .station (b i) :=
        ⟨fun i => Classical.choose (k i), fun i => Classical.choose_spec (k i)⟩
      have eq : q = fun i => .station (b i) := funext fun i => (hb i).2
      subst eq
      refine ⟨.station b, .station b fun i => ?_, .cross (fun i => (hb i).1) one⟩
      rw [(S i).rise _ _ (hb i).1, (S o).rise _ _ (hb o).1, lev i]
    · have k : ∀ i, ∃ b, (S i).up (a i) b ∧ 1 < w ((S o).level (a o)) ∧
          q i = .inside (a i) b 1 := by
        intro i
        have e := e i
        have l := lev i
        generalize q i = y at e
        cases e with
        | cross u g => rw [l] at g; exact absurd g one
        | enter u g => rw [l] at g; exact ⟨_, u, g, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b : ∀ i, V i, ∀ i, (S i).up (a i) (b i) ∧
          1 < w ((S o).level (a o)) ∧ q i = .inside (a i) (b i) 1 :=
        ⟨fun i => Classical.choose (k i), fun i => Classical.choose_spec (k i)⟩
      have eq : q = fun i => .inside (a i) (b i) 1 := funext fun i => (hb i).2.2
      subst eq
      exact ⟨.inside a b 1, .inside a b 1 lev, .enter (fun i => (hb i).1) (hb o).2.1⟩
  | inside a b k lev =>
    have u : ∀ i, (S i).up (a i) (b i) ∧ 0 < k := by
      intro i
      have e := e i
      generalize q i = y at e
      cases e with
      | inner u p _ => exact ⟨u, p⟩
      | leave u p _ => exact ⟨u, p⟩
    by_cases one : k + 1 = w ((S o).level (a o))
    · have eq : q = fun i => .station (b i) := by
        funext i
        have e := e i
        have l := lev i
        generalize q i = y at e
        cases e with
        | inner _ _ g => rw [l] at g; omega
        | leave _ _ _ => rfl
      subst eq
      refine ⟨.station b, .station b fun i => ?_, .leave (fun i => (u i).1) (u o).2 one⟩
      rw [(S i).rise _ _ (u i).1, (S o).rise _ _ (u o).1, lev i]
    · have k' : ∀ i, k + 1 < w ((S o).level (a o)) ∧ q i = .inside (a i) (b i) (k+1) := by
        intro i
        have e := e i
        have l := lev i
        generalize q i = y at e
        cases e with
        | inner _ _ g => rw [l] at g; exact ⟨g, rfl⟩
        | leave _ _ g => rw [l] at g; exact absurd g one
      have eq : q = fun i => .inside (a i) (b i) (k+1) := funext fun i => (k' i).2
      subst eq
      exact ⟨.inside a b (k+1), .inside a b (k+1) lev, .inner (fun i => (u i).1) (u o).2 (k' o).1⟩

theorem align_down {p q : ∀ i, Place (V i)} {P} (h : Align S o p P)
    (e : ∀ i, SubUp (S i) w (q i) (p i)) :
    ∃ Q, Align S o q Q ∧ SubUp (Joint S o) w Q P := by
  cases h with
  | station b lev =>
    have k : ∀ i, ∃ a, (S i).up a (b i) ∧ ((w ((S i).level a) = 1 ∧ q i = .station a) ∨
        ∃ k, 0 < k ∧ k + 1 = w ((S i).level a) ∧ q i = .inside a (b i) k) := by
      intro i
      have e := e i
      generalize q i = y at e
      cases e with
      | cross u g => exact ⟨_, u, .inl ⟨g, rfl⟩⟩
      | leave u p g => exact ⟨_, u, .inr ⟨_, p, g, rfl⟩⟩
    obtain ⟨a, ha⟩ : ∃ a : ∀ i, V i, ∀ i, (S i).up (a i) (b i) ∧
        ((w ((S i).level (a i)) = 1 ∧ q i = .station (a i)) ∨
        ∃ k, 0 < k ∧ k + 1 = w ((S i).level (a i)) ∧ q i = .inside (a i) (b i) k) :=
      ⟨fun i => Classical.choose (k i), fun i => Classical.choose_spec (k i)⟩
    have lev' : ∀ i, (S i).level (a i) = (S o).level (a o) := by
      intro i
      have := (S i).rise _ _ (ha i).1
      have := (S o).rise _ _ (ha o).1
      have := lev i
      omega
    by_cases one : w ((S o).level (a o)) = 1
    · have eq : q = fun i => .station (a i) := by
        funext i
        rcases (ha i).2 with ⟨_, h⟩ | ⟨k, p, g, _⟩
        · exact h
        · rw [lev' i] at g; omega
      subst eq
      exact ⟨.station a, .station a lev', .cross (fun i => (ha i).1) one⟩
    · have eq : q = fun i => .inside (a i) (b i) (w ((S o).level (a o)) - 1) := by
        funext i
        rcases (ha i).2 with ⟨g, _⟩ | ⟨k, p, g, h⟩
        · rw [lev' i] at g; exact absurd g one
        · rw [lev' i] at g
          have : k = w ((S o).level (a o)) - 1 := by omega
          rw [h, this]
      have big : 0 < w ((S o).level (a o)) - 1 ∧
          w ((S o).level (a o)) - 1 + 1 = w ((S o).level (a o)) := by
        rcases (ha o).2 with ⟨g, _⟩ | ⟨k, p, g, _⟩
        · exact absurd g one
        · omega
      subst eq
      exact ⟨.inside a b _, .inside a b _ lev', .leave (fun i => (ha i).1) big.1 big.2⟩
  | inside a b k lev =>
    have u : ∀ i, (S i).up (a i) (b i) := by
      intro i
      have e := e i
      generalize q i = y at e
      cases e with
      | enter u _ => exact u
      | inner u _ _ => exact u
    by_cases one : k = 1
    · have k' : ∀ i, 1 < w ((S o).level (a o)) ∧ q i = .station (a i) := by
        intro i
        have e := e i
        have l := lev i
        generalize q i = y at e
        cases e with
        | enter _ g => rw [l] at g; exact ⟨g, rfl⟩
        | inner _ p g => omega
      have eq : q = fun i => .station (a i) := funext fun i => (k' i).2
      subst eq one
      exact ⟨.station a, .station a lev, .enter u (k' o).1⟩
    · have k' : ∀ i, 0 < k - 1 ∧ k - 1 + 1 = k ∧ k < w ((S o).level (a o)) ∧
          q i = .inside (a i) (b i) (k-1) := by
        intro i
        have e := e i
        have l := lev i
        generalize q i = y at e
        cases e with
        | enter _ g => exact absurd rfl one
        | inner _ p g => rw [l] at g; exact ⟨by omega, by omega, g, rfl⟩
      obtain ⟨c1, c2, c3, _⟩ := k' o
      have eq : q = fun i => .inside (a i) (b i) (k-1) := funext fun i => (k' i).2.2.2
      subst eq
      refine ⟨.inside a b (k-1), .inside a b (k-1) lev, ?_⟩
      have r : SubUp (Joint S o) w (.inside a b (k-1)) (.inside a b (k-1+1)) :=
        .inner u c1 (by rw [c2]; exact c3)
      rw [c2] at r
      exact r

theorem align_step {p q : ∀ i, Place (V i)} {P c} (h : Align S o p P)
    (e : ∀ i, Step (Sub (S i) w) c (p i) (q i)) :
    ∃ Q, Align S o q Q ∧ Step (Sub (Joint S o) w) c P Q := by
  cases c with
  | up => exact align_up h e
  | down => exact align_down h e
  | peekUp =>
    have eq : p = q := funext fun i => (e i).1
    subst eq
    obtain ⟨Q, _, r⟩ := align_up (q := fun i => Classical.choose (e i).2) h
      fun i => Classical.choose_spec (e i).2
    exact ⟨P, h, rfl, Q, r⟩
  | peekDown =>
    have eq : p = q := funext fun i => (e i).1
    subst eq
    obtain ⟨Q, _, r⟩ := align_down (q := fun i => Classical.choose (e i).2) h
      fun i => Classical.choose_spec (e i).2
    exact ⟨P, h, rfl, Q, r⟩

theorem align_run {W} {p q : ∀ i, Place (V i)} {P} (h : Align S o p P)
    (r : ∀ i, Run (Sub (S i) w) (p i) W (q i)) :
    ∃ Q, Align S o q Q ∧ Run (Sub (Joint S o) w) P W Q := by
  induction W generalizing p P with
  | nil =>
    have e : p = q := funext fun i => by
      have k := r i
      generalize p i = x at k
      generalize q i = y at k
      cases k; rfl
    subst e
    exact ⟨P, h, .nil _⟩
  | cons c t ih =>
    have k : ∀ i, ∃ d, Step (Sub (S i) w) c (p i) d ∧ Run (Sub (S i) w) d t (q i) := by
      intro i
      cases r i with
      | cons e r => exact ⟨_, e, r⟩
    obtain ⟨D, hD, e⟩ := align_step (q := fun i => Classical.choose (k i)) h
      fun i => (Classical.choose_spec (k i)).1
    obtain ⟨Q, hQ, r⟩ := ih hD fun i => (Classical.choose_spec (k i)).2
    exact ⟨Q, hQ, .cons e r⟩

theorem align_goal {P} {b : ∀ i, V i} (h : Align S o (fun i => .station (b i)) P) :
    P = .station b := by
  generalize e : (fun i => Place.station (b i)) = p at h
  cases h with
  | station a _ =>
    have : b = a := funext fun i => by
      have := congrFun e i
      injection this
    rw [this]
  | inside a c k _ => exact absurd (congrFun e o) (by intro h; injection h)

theorem sub_joint (lv : ∀ i, (S i).level (S i).start = (S o).level (S o).start) {W}
    (h : ∀ i, Solves (Sub (S i) w) W) : Solves (Sub (Joint S o) w) W := by
  obtain ⟨Q, a, r⟩ := align_run (Align.station (S := S) (o := o) (fun i => (S i).start) lv) h
  rw [align_goal a] at r
  exact r

end align

/-! ## Main statements -/

section main
variable {ι : Type v} {V : ι → Type u}

/-- **Peeks add nothing.** -/
theorem peeks_add_nothing (S : ∀ i, Mech (V i)) (o : ι) (T : Path)
    (lv : (S o).level (S o).start = T.height 0)
    (inc : ∀ W, Plain W → (∀ i, Solves (S i) W) → Solves T.mech W)
    (W : List Cmd) (h : ∀ i, Solves (S i) W) : Solves T.mech W :=
  peeks_one (J := Joint S o) lv (fun W p h => inc W p (solves_joint.1 h)) W (solves_joint.2 h)

/-- **Extra stations add nothing.** The widths `w` are the same for all mechanisms, and the
record may move freely among the new stations. -/
theorem subdivision_adds_nothing (S : ∀ i, Mech (V i)) (o : ι) (T : Path)
    (lv : ∀ i, (S i).level (S i).start = T.height 0)
    (inc : ∀ W, Plain W → (∀ i, Solves (S i) W) → Solves T.mech W)
    (w : Nat → Nat) (W : List Cmd) (h : ∀ i, Solves (Sub (S i) w) W) :
    Solves (Sub T.mech w) W :=
  sub_one (J := Joint S o) (lv o) (fun W p h => inc W p (solves_joint.1 h)) w W
    (sub_joint (fun i => (lv i).trans (lv o).symm) h)

end main

end SubdivisionSafe
