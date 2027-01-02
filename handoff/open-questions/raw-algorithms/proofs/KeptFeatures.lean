-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Every move of a puzzle spends one permission of one kind

A puzzle is a set of positions with moves and solved positions. Two puzzles are fairly equal
when a matching of positions answers every move on either side by exactly one move on the
other, and solved positions meet solved positions only. A pile is a list of positions of one
puzzle, moved one at a time, and it is solved when every part is solved at the same time.

A reading is a number for each position, added over the parts of a pile. It is kept when
fairly equal piles always have the same total (`Kept`).

`kept_distance` : a distance in moves to a set that fair equality respects is kept. So
`goal_distance` : the number of moves to a solved position is kept.
`kept_run` : the longest run of moves of one kind is kept, where two moves are of one kind
when they have the same effect on every kept reading (`Like`).
`calm_reached` : if from every position a solved one can be reached, and a position from
which no move leads to a fairly equal position, then from every position one can reach a
position in which every move changes some kept reading.
`one_permission` : if a move lowers the longest run of moves of some kind, then that is the
run of its own kind, and it goes down by one (`Permit.drop`). So a move spends one permission
of one kind and uses up nothing else.

These are the first steps of the proof that a puzzle is a pile of prime puzzles in at most
one way. The last steps are NOT in this file. They are written in
`research/universal/kept_features.md`. The definitions `Done`, `Both`, `Small` and `Prime` are
here for them and no theorem uses them yet.
-/

namespace KeptFeatures

/-- Positions, moves and solved positions. -/
structure Puzzle where
  S : Type
  step : S → S → Prop
  goal : S → Prop

/-- A matching that answers each move by exactly one move. -/
structure Matching (P Q : Puzzle) (R : P.S → Q.S → Prop) : Prop where
  goal : ∀ {p q}, R p q → (P.goal p ↔ Q.goal q)
  forth : ∀ {p q p'}, R p q → P.step p p' → ∃ q', Q.step q q' ∧ R p' q'
  back : ∀ {p q q'}, R p q → Q.step q q' → ∃ p', P.step p p' ∧ R p' q'

/-- Fair equality of two puzzles with their starts. -/
def Fair (P Q : Puzzle) (p : P.S) (q : Q.S) : Prop :=
  ∃ R : P.S → Q.S → Prop, Matching P Q R ∧ R p q

theorem fair_matching (P Q : Puzzle) : Matching P Q (Fair P Q) where
  goal := fun ⟨_, m, r⟩ => m.goal r
  forth := fun ⟨R, m, r⟩ s => by
    obtain ⟨q', s', r'⟩ := m.forth r s
    exact ⟨q', s', R, m, r'⟩
  back := fun ⟨R, m, r⟩ s => by
    obtain ⟨q', s', r'⟩ := m.back r s
    exact ⟨q', s', R, m, r'⟩

theorem Fair.refl (P : Puzzle) (p : P.S) : Fair P P p p :=
  ⟨Eq, ⟨fun h => h ▸ Iff.rfl, fun h s => ⟨_, h ▸ s, rfl⟩, fun h s => ⟨_, h ▸ s, rfl⟩⟩, rfl⟩

theorem Fair.symm {P Q : Puzzle} {p : P.S} {q : Q.S} : Fair P Q p q → Fair Q P q p :=
  fun ⟨R, m, r⟩ => ⟨fun a b => R b a,
    ⟨fun h => (m.goal h).symm, fun h s => m.back h s, fun h s => m.forth h s⟩, r⟩

theorem Fair.trans {P Q T : Puzzle} {p : P.S} {q : Q.S} {t : T.S}
    (h : Fair P Q p q) (k : Fair Q T q t) : Fair P T p t := by
  obtain ⟨R, m, r⟩ := h
  obtain ⟨R', m', r'⟩ := k
  refine ⟨fun a c => ∃ b, R a b ∧ R' b c, ⟨?_, ?_, ?_⟩, q, r, r'⟩
  · rintro a c ⟨b, x, y⟩; exact (m.goal x).trans (m'.goal y)
  · rintro a c a' ⟨b, x, y⟩ s
    obtain ⟨b', s', x'⟩ := m.forth x s
    obtain ⟨c', s'', y'⟩ := m'.forth y s'
    exact ⟨c', s'', b', x', y'⟩
  · rintro a c c' ⟨b, x, y⟩ s
    obtain ⟨b', s', x'⟩ := m'.back y s
    obtain ⟨a', s'', y'⟩ := m.back x s'
    exact ⟨a', s'', b', y', x'⟩

/-- Positions that can be reached. -/
inductive Reach (P : Puzzle) : P.S → P.S → Prop
  | here (p) : Reach P p p
  | more {p q r} : P.step p q → Reach P q r → Reach P p r

theorem Reach.trans {P : Puzzle} {p q r : P.S} (h : Reach P p q) (k : Reach P q r) :
    Reach P p r := by
  induction h with
  | here => exact k
  | more s _ ih => exact .more s (ih k)

/-- Nothing to do: solved and without moves. -/
def Done (P : Puzzle) (p : P.S) : Prop := P.goal p ∧ ∀ q, ¬ P.step p q

theorem Done.fair {P Q : Puzzle} {p : P.S} {q : Q.S} (h : Fair P Q p q) (d : Done P p) :
    Done Q q := by
  refine ⟨((fair_matching P Q).goal h).1 d.1, fun q' s => ?_⟩
  obtain ⟨p', s', _⟩ := (fair_matching P Q).back h s
  exact d.2 _ s'

/-- Two puzzles side by side, one move in one of them at a time, solved when both are. -/
def Both (P Q : Puzzle) : Puzzle where
  S := P.S × Q.S
  step a b := (P.step a.1 b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ Q.step a.2 b.2)
  goal a := P.goal a.1 ∧ Q.goal a.2

/-- Finitely many positions can be reached. -/
def Small (P : Puzzle) (p : P.S) : Prop := ∃ l : List P.S, ∀ q, Reach P p q → q ∈ l

/-- A puzzle with something to do that is no pile of two such puzzles. -/
def Prime (P : Puzzle) (p : P.S) : Prop :=
  ¬ Done P p ∧ ∀ (X Y : Puzzle) (x : X.S) (y : Y.S), Small X x → Small Y y →
    Fair P (Both X Y) p (x, y) → Done X x ∨ Done Y y

/-- One move in one member of a list. -/
inductive Turn (r : α → α → Prop) : List α → List α → Prop
  | head {a b l} : r a b → Turn r (a :: l) (b :: l)
  | tail {a l l'} : Turn r l l' → Turn r (a :: l) (a :: l')

/-- A pile of any number of positions of one puzzle. -/
def Pile (P : Puzzle) : Puzzle where
  S := List P.S
  step := Turn P.step
  goal l := ∀ a ∈ l, P.goal a

def total (g : α → Int) : List α → Int
  | [] => 0
  | a :: l => g a + total g l

theorem turn_total {r : α → α → Prop} {A B : List α} (h : Turn r A B) :
    ∃ a b, a ∈ A ∧ r a b ∧ ∀ g : α → Int, total g B - total g A = g b - g a := by
  induction h with
  | @head a b l s => exact ⟨a, b, by simp, s, fun g => by simp [total]; omega⟩
  | @tail a l l' _ ih =>
    obtain ⟨x, y, m, s, e⟩ := ih
    exact ⟨x, y, by simp [m], s, fun g => by have := e g; simp [total]; omega⟩

theorem turn_of_mem {r : α → α → Prop} {A : List α} {a b : α} (m : a ∈ A) (s : r a b) :
    ∃ B, Turn r A B ∧ ∀ g : α → Int, total g B - total g A = g b - g a := by
  induction A with
  | nil => simp at m
  | cons x l ih =>
    rcases List.mem_cons.1 m with e | m
    · subst e
      exact ⟨b :: l, .head s, fun g => by simp [total]; omega⟩
    · obtain ⟨B, t, e⟩ := ih m
      exact ⟨x :: B, .tail t, fun g => by have := e g; simp [total]; omega⟩

theorem Turn.mono {r r' : α → α → Prop} (h : ∀ a b, r a b → r' a b) {A B : List α}
    (t : Turn r A B) : Turn r' A B := by
  induction t with
  | head s => exact .head (h _ _ s)
  | tail _ ih => exact .tail ih

section One
variable (P : Puzzle)

/-- Fair equality of two piles. -/
def Alike (A B : List P.S) : Prop := Fair (Pile P) (Pile P) A B

/-- A reading that fair equality of piles respects. -/
def Kept (g : P.S → Int) : Prop :=
  ∀ A B : List P.S, Alike P A B → total g A = total g B

variable {P}

theorem total_nonneg {d : α → Nat} : ∀ A : List α, 0 ≤ total (fun a => (d a : Int)) A
  | [] => by simp [total]
  | a :: l => by have := total_nonneg (d := d) l; simp [total]; omega

theorem total_zero {d : α → Nat} : ∀ {A : List α}, total (fun a => (d a : Int)) A = 0 →
    ∀ a ∈ A, d a = 0
  | [], _ => by simp
  | a :: l, h => by
    have := total_nonneg (d := d) l
    simp only [total] at h
    intro b m
    rcases List.mem_cons.1 m with e | m
    · subst e; omega
    · exact total_zero (A := l) (by omega) b m

theorem total_pos {d : α → Nat} : ∀ {A : List α}, 0 < total (fun a => (d a : Int)) A →
    ∃ a ∈ A, 0 < d a
  | [], h => by simp [total] at h
  | a :: l, h => by
    by_cases p : 0 < d a
    · exact ⟨a, by simp, p⟩
    · obtain ⟨b, m, q⟩ := total_pos (A := l) (d := d) (by simp only [total] at h; omega)
      exact ⟨b, by simp [m], q⟩

theorem zero_total {d : α → Nat} : ∀ {A : List α}, (∀ a ∈ A, d a = 0) →
    total (fun a => (d a : Int)) A = 0
  | [], _ => rfl
  | a :: l, h => by
    have := zero_total (A := l) (d := d) fun b m => h b (by simp [m])
    have := h a (by simp)
    simp only [total]; omega

/-- **Distances are kept.** The number of moves to a set of positions that fair equality
respects is kept, and it adds over the parts of a pile. -/
theorem kept_distance (d : P.S → Nat)
    (near : ∀ a b, P.step a b → d a ≤ d b + 1)
    (down : ∀ a, 0 < d a → ∃ b, P.step a b ∧ d b + 1 = d a)
    (flat : ∀ A B : List P.S, Alike P A B → (∀ a ∈ A, d a = 0) → ∀ b ∈ B, d b = 0) :
    Kept P (fun a => (d a : Int)) := by
  have key : ∀ (n : Nat) (A B : List P.S), total (fun a => (d a : Int)) A = n →
      Alike P A B →
      total (fun a => (d a : Int)) B ≤ total (fun a => (d a : Int)) A := by
    intro n
    induction n with
    | zero =>
      intro A B e f
      rw [zero_total (flat A B f (total_zero (by simpa using e)))]; omega
    | succ n ih =>
      intro A B e f
      obtain ⟨a, m, p⟩ := total_pos (A := A) (d := d) (by omega)
      obtain ⟨b, s, q⟩ := down a p
      obtain ⟨A', t, v⟩ := turn_of_mem m s
      obtain ⟨B', t', f'⟩ := (fair_matching _ _).forth f t
      have v1 := v (fun a => (d a : Int))
      have := ih A' B' (by omega) f'
      obtain ⟨x, y, _, s', w⟩ := turn_total t'
      have w1 := w (fun a => (d a : Int))
      have := near x y s'
      omega
  intro A B f
  have h1 := total_nonneg (d := d) A
  have h2 := total_nonneg (d := d) B
  have := key (total (fun a => (d a : Int)) A).toNat A B (Int.toNat_of_nonneg h1).symm f
  have := key (total (fun a => (d a : Int)) B).toNat B A (Int.toNat_of_nonneg h2).symm f.symm
  omega

/-- Moves with the same effect on every kept reading as the move from `s` to `t`. -/
def Like (s t a b : P.S) : Prop :=
  P.step a b ∧ ∀ g, Kept P g → g b - g a = g t - g s

/-- The longest run of moves of one kind. -/
structure Run (s t : P.S) (f : P.S → Nat) : Prop where
  less : ∀ a b, Like s t a b → f b + 1 ≤ f a
  next : ∀ a, 0 < f a → ∃ b, Like s t a b ∧ f b + 1 = f a

theorem kept_run {s t : P.S} {f : P.S → Nat} (r : Run s t f) :
    Kept P (fun a => (f a : Int)) := by
  have key : ∀ (n : Nat) (A B : List P.S), total (fun a => (f a : Int)) A = n →
      Alike P A B →
      total (fun a => (f a : Int)) A ≤ total (fun a => (f a : Int)) B := by
    intro n
    induction n with
    | zero => intro A B e _; have := total_nonneg (d := f) B; omega
    | succ n ih =>
      intro A B e h
      obtain ⟨a, m, p⟩ := total_pos (A := A) (d := f) (by omega)
      obtain ⟨b, z, q⟩ := r.next a p
      obtain ⟨A', t', v⟩ := turn_of_mem m z.1
      obtain ⟨B', t'', h'⟩ := (fair_matching _ _).forth h t'
      have v1 := v (fun a => (f a : Int))
      have := ih A' B' (by omega) h'
      obtain ⟨x, y, _, s', w⟩ := turn_total t''
      have l : Like s t x y := by
        refine ⟨s', fun g k => ?_⟩
        have := w g; have := v g; have := k A B h; have := k A' B' h'
        have := z.2 g k
        omega
      have := r.less x y l
      have w1 := w (fun a => (f a : Int))
      omega
  intro A B h
  have h1 := total_nonneg (d := f) A
  have h2 := total_nonneg (d := f) B
  have := key (total (fun a => (f a : Int)) A).toNat A B (Int.toNat_of_nonneg h1).symm h
  have := key (total (fun a => (f a : Int)) B).toNat B A (Int.toNat_of_nonneg h2).symm h.symm
  omega

theorem greatest {Q : Nat → Prop} : ∀ (N : Nat), Q 0 → (∀ k, Q k → k ≤ N) →
    ∃ m, Q m ∧ ∀ k, Q k → k ≤ m
  | 0, z, h => ⟨0, z, h⟩
  | N + 1, z, h => by
    by_cases q : Q (N + 1)
    · exact ⟨N + 1, q, h⟩
    · refine greatest N z fun k hk => ?_
      have := h k hk
      rcases Nat.lt_or_ge N k with l | l
      · have : k = N + 1 := by omega
        exact absurd (this ▸ hk) q
      · exact l

theorem least {Q : Nat → Prop} (h : ∃ k, Q k) : ∃ m, Q m ∧ ∀ k, Q k → m ≤ k := by
  obtain ⟨k, hk⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases q : ∃ j, j < k ∧ Q j
    · obtain ⟨j, l, hj⟩ := q; exact ih j l hj
    · refine ⟨k, hk, fun j hj => ?_⟩
      rcases Nat.lt_or_ge j k with l | l
      · exact absurd ⟨j, l, hj⟩ q
      · exact l

def Chain (s t : P.S) : Nat → P.S → Prop
  | 0, _ => True
  | k + 1, a => ∃ b, Like s t a b ∧ Chain s t k b

theorem run_exists {s t : P.S} (r : P.S → Nat) (h : ∀ a b, Like s t a b → r b + 1 ≤ r a) :
    ∃ f, Run s t f := by
  have bound : ∀ k a, Chain s t k a → k ≤ r a := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih => rintro a ⟨b, l, c⟩; have := ih b c; have := h a b l; omega
  have ex : ∀ a, ∃ m, Chain s t m a ∧ ∀ k, Chain s t k a → k ≤ m :=
    fun a => greatest (r a) trivial fun k c => bound k a c
  refine ⟨fun a => Classical.choose (ex a), ?_, ?_⟩
  · intro a b l
    exact (Classical.choose_spec (ex a)).2 (Classical.choose (ex b) + 1)
      ⟨b, l, (Classical.choose_spec (ex b)).1⟩
  · intro a p
    dsimp only at p ⊢
    have c := (Classical.choose_spec (ex a)).1
    have top := (Classical.choose_spec (ex a)).2
    revert c p top
    cases Classical.choose (ex a) with
    | zero => intro p; exact absurd p (Nat.lt_irrefl 0)
    | succ k =>
      rintro _ ⟨b, l, c⟩ top
      refine ⟨b, l, ?_⟩
      have h1 := (Classical.choose_spec (ex b)).2 k c
      have h2 := top (Classical.choose (ex b) + 1)
        ⟨b, l, (Classical.choose_spec (ex b)).1⟩
      omega

def Walk (P : Puzzle) (T : P.S → Prop) : Nat → P.S → Prop
  | 0, a => T a
  | k + 1, a => ∃ b, P.step a b ∧ Walk P T k b

theorem distance_exists (T : P.S → Prop) (h : ∀ a, ∃ b, Reach P a b ∧ T b) :
    ∃ d : P.S → Nat, (∀ a b, P.step a b → d a ≤ d b + 1) ∧
      (∀ a, 0 < d a → ∃ b, P.step a b ∧ d b + 1 = d a) ∧ ∀ a, d a = 0 ↔ T a := by
  have ex : ∀ a, ∃ m, Walk P T m a ∧ ∀ k, Walk P T k a → m ≤ k := by
    intro a
    refine least ?_
    obtain ⟨b, r, t⟩ := h a
    induction r with
    | here => exact ⟨0, t⟩
    | more s _ ih => obtain ⟨k, w⟩ := ih t; exact ⟨k + 1, _, s, w⟩
  have near : ∀ a b, P.step a b → Classical.choose (ex a) ≤ Classical.choose (ex b) + 1 :=
    fun a b s => (Classical.choose_spec (ex a)).2 _ ⟨b, s, (Classical.choose_spec (ex b)).1⟩
  refine ⟨fun a => Classical.choose (ex a), near, ?_, ?_⟩
  · intro a p
    dsimp only at p ⊢
    have c := (Classical.choose_spec (ex a)).1
    have n := near a
    revert c p n
    cases Classical.choose (ex a) with
    | zero => intro p; exact absurd p (Nat.lt_irrefl 0)
    | succ k =>
      rintro _ ⟨b, s, c⟩ n
      refine ⟨b, s, ?_⟩
      have h1 := (Classical.choose_spec (ex b)).2 k c
      have h2 := n b s
      omega
  · intro a
    constructor
    · intro e
      have c := (Classical.choose_spec (ex a)).1
      dsimp only at e
      rw [e] at c
      exact c
    · intro t
      have := (Classical.choose_spec (ex a)).2 0 t
      dsimp only
      omega

/-- From every position a solved one can be reached, and a position from which no move leads
to a fairly equal position. -/
structure Fine (P : Puzzle) : Prop where
  solvable : ∀ a, ∃ b, Reach P a b ∧ P.goal b
  calm : ∀ a, ∃ b, Reach P a b ∧ ∀ c, P.step b c → ¬ Fair P P b c

/-- The positions are listed. -/
def Listed (P : Puzzle) : Prop := ∃ l : List P.S, ∀ a, a ∈ l

/-- A move that no kept reading sees. -/
def Idle (a b : P.S) : Prop := P.step a b ∧ ∀ g, Kept P g → g b = g a

theorem bounded (fin : Listed P) (g : P.S → Int) : ∃ M : Nat, ∀ a, (g a).natAbs ≤ M := by
  obtain ⟨l, h⟩ := fin
  have : ∀ l : List P.S, ∃ M : Nat, ∀ a ∈ l, (g a).natAbs ≤ M := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons x l ih =>
      obtain ⟨M, k⟩ := ih
      refine ⟨M + (g x).natAbs, fun a m => ?_⟩
      rcases List.mem_cons.1 m with e | m
      · subst e; omega
      · have := k a m; omega
  obtain ⟨M, k⟩ := this l
  exact ⟨M, fun a => k a (h a)⟩

theorem run_of_move (fin : Listed P) {s t : P.S} (h : P.step s t) (n : ¬ Idle s t) :
    ∃ f, Run s t f := by
  have : ∃ g, Kept P g ∧ g t ≠ g s := by
    refine Classical.byContradiction fun no => n ⟨h, fun g k => ?_⟩
    exact Classical.byContradiction fun e => no ⟨g, k, e⟩
  obtain ⟨g, k, ne⟩ := this
  obtain ⟨M, b⟩ := bounded fin g
  by_cases up : g s < g t
  · refine run_exists (fun a => (M - g a).toNat) fun x y l => ?_
    have := l.2 g k; have := b x; have := b y
    have := Int.toNat_of_nonneg (show 0 ≤ (M : Int) - g x by omega)
    have := Int.toNat_of_nonneg (show 0 ≤ (M : Int) - g y by omega)
    dsimp only; omega
  · refine run_exists (fun a => (M + g a).toNat) fun x y l => ?_
    have := l.2 g k; have := b x; have := b y
    have := Int.toNat_of_nonneg (show 0 ≤ (M : Int) + g x by omega)
    have := Int.toNat_of_nonneg (show 0 ≤ (M : Int) + g y by omega)
    dsimp only; omega

theorem goal_distance (fine : Fine P) : ∃ d : P.S → Nat, Kept P (fun a => (d a : Int)) ∧
    (∀ a, 0 < d a → ∃ b, P.step a b ∧ d b + 1 = d a) ∧ ∀ a, d a = 0 ↔ P.goal a := by
  obtain ⟨d, near, down, zero⟩ := distance_exists P.goal fine.solvable
  refine ⟨d, kept_distance d near down ?_, down, zero⟩
  intro A B f h b m
  have : (Pile P).goal A := fun a m => (zero a).1 (h a m)
  exact (zero b).2 (((fair_matching _ _).goal f).1 this b m)

theorem calm_reached (fin : Listed P) (fine : Fine P) (a : P.S) :
    ∃ b, Reach P a b ∧ ¬ ∃ c, Idle b c := by
  refine Classical.byContradiction fun no => ?_
  have all : ∀ b, Reach P a b → ∃ c, Idle b c := fun b r =>
    Classical.byContradiction fun n => no ⟨b, r, n⟩
  obtain ⟨d, kd, _, zero⟩ := goal_distance fine
  let R : P.S → P.S → Prop := fun u w =>
    Reach P a u ∧ Reach P a w ∧ ∀ g, Kept P g → g u = g w
  have tr : ∀ u v, Reach P a u → P.step u v → Reach P a v := fun u v r s =>
    r.trans (.more s (.here v))
  have half : ∀ u w u', R u w → P.step u u' → ∃ w', P.step w w' ∧ R u' w' := by
    rintro u w u' ⟨ru, rw, e⟩ s
    by_cases i : Idle u u'
    · obtain ⟨c, j⟩ := all w rw
      exact ⟨c, j.1, tr _ _ ru s, tr _ _ rw j.1, fun g k => by
        have := e g k; have := i.2 g k; have := j.2 g k; omega⟩
    · obtain ⟨f, r⟩ := run_of_move fin s i
      have h1 := r.less u u' ⟨s, fun _ _ => rfl⟩
      have h2 := e _ (kept_run r)
      obtain ⟨c, l, _⟩ := r.next w (by omega)
      exact ⟨c, l.1, tr _ _ ru s, tr _ _ rw l.1, fun g k => by
        have := e g k; have := l.2 g k; omega⟩
  have m : Matching P P R := by
    refine ⟨?_, fun h s => half _ _ _ h s, ?_⟩
    · rintro u w ⟨_, _, e⟩
      have := e _ kd
      rw [← zero, ← zero]; omega
    · rintro u w w' ⟨ru, rw, e⟩ s
      obtain ⟨u', s', x, y, z⟩ := half w u w' ⟨rw, ru, fun g k => (e g k).symm⟩ s
      exact ⟨u', s', y, x, fun g k => (z g k).symm⟩
  obtain ⟨b, r, c⟩ := fine.calm a
  obtain ⟨b', i⟩ := all b r
  exact c b' i.1 ⟨R, m, r, tr _ _ r i.1, fun g k => (i.2 g k).symm⟩

theorem calm_distance (fin : Listed P) (fine : Fine P) :
    ∃ d : P.S → Nat, Kept P (fun a => (d a : Int)) ∧
    (∀ a, 0 < d a → ∃ b, P.step a b ∧ d b + 1 = d a) ∧ ∀ a, d a = 0 ↔ ¬ ∃ b, Idle a b := by
  obtain ⟨d, near, down, zero⟩ :=
    distance_exists (fun a => ¬ ∃ b, Idle (P := P) a b) (calm_reached fin fine)
  refine ⟨d, kept_distance d near down ?_, down, zero⟩
  intro A B f h b m
  refine (zero b).2 ?_
  rintro ⟨c, i⟩
  obtain ⟨B', t, v⟩ := turn_of_mem m i.1
  obtain ⟨A', t', f'⟩ := (fair_matching _ _).back f t
  obtain ⟨x, y, mx, s, w⟩ := turn_total t'
  refine (zero x).1 (h x mx) ⟨y, s, fun g k => ?_⟩
  have := v g; have := w g; have := k A B f; have := k A' B' f'; have := i.2 g k
  omega

/-- The reading `f` counts the permissions for the kind of move that leads from `s` to `t`. -/
def Permit (f : P.S → Nat) (s t : P.S) : Prop := P.step s t ∧ ¬ Idle s t ∧ Run s t f

theorem Permit.kept {f : P.S → Nat} {s t : P.S} (h : Permit f s t) :
    Kept P (fun a => (f a : Int)) := kept_run h.2.2

theorem Permit.drop {f : P.S → Nat} {s t : P.S} (h : Permit f s t) : f t + 1 = f s := by
  have h1 := h.2.2.less s t ⟨h.1, fun _ _ => rfl⟩
  obtain ⟨b, l, e⟩ := h.2.2.next s (by omega)
  have := l.2 _ h.kept
  omega

/-- **Every move spends one permission of one kind.** A kind of permission that goes down
in a move is the kind which that move asks for, and it goes down by one. -/
theorem one_permission {p q : P.S → Nat} {s t s' t' : P.S} (hp : Permit p s t)
    (hq : Permit q s' t') (less : q t < q s) : q = p := by
  have dp := hp.drop
  have low : ∀ n x, p x = n → p x * (q s - q t) ≤ q x := by
    intro n
    induction n with
    | zero => intro x e; rw [e]; simp
    | succ n ih =>
      intro x e
      obtain ⟨y, l, r⟩ := hp.2.2.next x (by omega)
      have h1 := ih y (by omega)
      have h2 := l.2 _ hq.kept
      rw [← r, Nat.add_mul, Nat.one_mul]
      omega
  have line : ∀ n x, q x = n → (p x : Int) = q x * ((p s' : Int) - p t') := by
    intro n
    induction n with
    | zero =>
      intro x e
      have h := low _ x rfl
      rw [e] at h ⊢
      have : 0 < q s - q t := by omega
      have : p x = 0 := by
        rcases Nat.eq_zero_or_pos (p x) with z | z
        · exact z
        · have := Nat.mul_pos z this; omega
      rw [this]; simp
    | succ n ih =>
      intro x e
      obtain ⟨y, l, r⟩ := hq.2.2.next x (by omega)
      have h1 := ih y (by omega)
      have h2 := l.2 _ hp.kept
      rw [← r]
      have : ((q y + 1 : Nat) : Int) * ((p s' : Int) - p t')
          = (q y : Int) * ((p s' : Int) - p t') + ((p s' : Int) - p t') := by
        rw [Int.ofNat_add, Int.add_mul]; simp
      rw [this, ← h1]; omega
  have h1 := line _ s rfl
  have big : 0 < (p s' : Int) - p t' := by
    refine Classical.byContradiction fun n => ?_
    have := Int.mul_nonneg (Int.ofNat_nonneg (q s)) (show 0 ≤ (p t' : Int) - p s' by omega)
    have e : (q s : Int) * ((p t' : Int) - p s') = - ((q s : Int) * ((p s' : Int) - p t')) := by
      rw [← Int.mul_neg]; congr 1; omega
    rw [e, ← h1] at this
    omega
  have up : ∀ x, q x ≤ p x := by
    intro x
    have h := line _ x rfl
    have : (q x : Int) * 1 ≤ q x * ((p s' : Int) - p t') :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have down : ∀ x, p x ≤ q x := by
    intro x
    have h := low _ x rfl
    have : p x * 1 ≤ p x * (q s - q t) := Nat.mul_le_mul_left _ (by omega)
    omega
  funext x
  exact Nat.le_antisymm (up x) (down x)

end One

end KeptFeatures

#print axioms KeptFeatures.kept_distance
#print axioms KeptFeatures.kept_run
#print axioms KeptFeatures.calm_reached
#print axioms KeptFeatures.calm_distance
#print axioms KeptFeatures.one_permission
