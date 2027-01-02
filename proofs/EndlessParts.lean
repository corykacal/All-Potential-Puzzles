/-!
How many endless parts does an endless puzzle need?

This file needs nothing but Lean 4. No other file has to be prepended.

A puzzle may have infinitely many positions, like a track that never ends. A part is finite if it has
finitely many stops, and endless if its stops are 0, 1, 2 and so on, like a slider on an endless rail.
The first three results are about machines with finitely many parts and finitely many rules, where no
rule looks at more than three parts (`Made`).

What is proved:

* `made_zero`. Without an endless part one can make exactly the puzzles with reversible moves and
  finitely many positions.
* `made_one`. With one endless part one can make exactly the reversible puzzles whose positions lie
  along an endless road on which the number of positions at one place is bounded (`Road`).
* `made_two`. With two endless parts one can make exactly the reversible puzzles whose positions can be
  numbered. A third endless part adds nothing.
* `board_needs_two`. The endless board needs two endless parts.
* `finite_of_seen`. Infinitely many finite parts are not enough. If the player can recognise every
  position by looking at finitely many parts, then the machine shows only finitely many positions.
* `plates_enough`. Infinitely many plates are enough if play starts in a tame state, in which only
  finitely many plates are away from stop 0. Then there are also lost states, in which no look at
  finitely many plates tells the position, but play never gets there.

What is not covered. A rule about an endless part may be any condition on its stops, also one that no
program can check. `EndlessRails.lean` has simple rules and treats puzzles whose moves a program can
list. Moves are reversible here. Endless rails are a limit idea and no object that can be built.
-/

namespace EndlessParts

variable {I K P S : Type}

/-! ### Puzzles and plays -/

/-- A puzzle is a collection of positions with moves between them. There may be infinitely many
positions. A move may change as many things at once as it likes. It only has to change the
position. -/
structure Puzzle (P : Type) where
  move : P → P → Prop
  changes : ∀ p, ¬ move p p

/-- Every move can be made backwards. -/
def Puzzle.Reversible (Z : Puzzle P) : Prop := ∀ p q, Z.move p q → Z.move q p

/-- A solution with exactly `k` moves. -/
inductive Puzzle.Route (Z : Puzzle P) (p : P) : Nat → P → Prop
  | stay : Route Z p 0 p
  | move {k q r} : Route Z p k q → Z.move q r → Route Z p (k + 1) r

/-- A play is a walk from one state to the next. The number counts how often the reading changes. -/
inductive Run (step : S → S → Prop) (read : S → P) (a : S) : Nat → S → Prop
  | stay : Run step read a 0 a
  | still {k b c} : Run step read a k b → step b c → read c = read b → Run step read a k c
  | turn {k b c} : Run step read a k b → step b c → read c ≠ read b →
      Run step read a (k + 1) c

/-! ### Machines -/

/-- A machine has parts `I` and rules `K`. Each part slides along its own rail with the stops
0, 1, 2 and so on. Each rule looks at finitely many parts and says yes or no. -/
structure Machine (I K : Type) where
  parts : K → List I
  ok : K → (I → Nat) → Prop
  only : ∀ k s t, (∀ i, i ∈ parts k → s i = t i) → ok k s → ok k t

/-- A state is legal when every rule says yes. -/
def Machine.Legal (M : Machine I K) (s : I → Nat) : Prop := ∀ k, M.ok k s

/-- One part slides to the next stop and all other parts stay. -/
def Slide (s t : I → Nat) : Prop := ∃ i, (t i = s i + 1 ∨ s i = t i + 1) ∧ ∀ j, j ≠ i → t j = s j

/-- A single move of the machine leads from a legal state to a legal state. -/
def Machine.Step (M : Machine I K) (s t : I → Nat) : Prop := M.Legal s ∧ M.Legal t ∧ Slide s t

/-- The player can tell the position in state `s` by looking at finitely many parts. -/
def Machine.Seen (M : Machine I K) (read : (I → Nat) → P) (s : I → Nat) : Prop :=
  ∃ l : List I, ∀ t, M.Legal t → (∀ i, i ∈ l → t i = s i) → read t = read s

/-- The parts in the list `l` decide the position in all legal states. -/
def Machine.Decides (M : Machine I K) (read : (I → Nat) → P) (l : List I) : Prop :=
  ∀ s t, M.Legal s → M.Legal t → (∀ i, i ∈ l → s i = t i) → read s = read t

/-! ### A largest collection

If every finite part of a collection is fine, the collection is called fine. We need a largest
fine collection. It is built from below by adding one thing after another. -/

section largest

variable {α : Type} {f : (α → Prop) → α → Prop}

/-- The collections that come up while we build from below. -/
inductive Tower (f : (α → Prop) → α → Prop) : (α → Prop) → Prop
  | next {A} : Tower f A → Tower f (f A)
  | join (C : (α → Prop) → Prop) : (∀ A, C A → Tower f A) → Tower f fun x => ∃ A, C A ∧ A x

/-- Everything in `A` is in `B`. -/
def Inside (A B : α → Prop) : Prop := ∀ x, A x → B x

theorem Inside.eq {A B : α → Prop} (h : Inside A B) (h' : Inside B A) : A = B :=
  funext fun x => propext ⟨h x, h' x⟩

theorem tower_above (grow : ∀ A, Inside A (f A)) {B : α → Prop}
    (h : ∀ A, Tower f A → Inside A B → Inside (f A) B ∨ Inside B A) {A : α → Prop}
    (hA : Tower f A) : Inside A B ∨ Inside (f B) A := by
  induction hA with
  | @next A hA ih =>
    rcases ih with i | i
    · rcases h A hA i with j | j
      · exact Or.inl j
      · rw [i.eq j]
        exact Or.inr fun _ hx => hx
    · exact Or.inr fun x hx => grow A x (i x hx)
  | join C hC ih =>
    by_cases all : ∀ A, C A → Inside A B
    · exact Or.inl fun x ⟨A, hA, hx⟩ => all A hA x hx
    · obtain ⟨A, hA⟩ := Classical.not_forall.1 all
      obtain ⟨cA, nA⟩ := Classical.not_imp.1 hA
      exact Or.inr fun x hx => ⟨A, cA, (ih A cA).resolve_left nA x hx⟩

/-- Of any two collections that come up one is inside the other. -/
theorem tower_line (grow : ∀ A, Inside A (f A)) {A B : α → Prop} (hA : Tower f A)
    (hB : Tower f B) : Inside A B ∨ Inside B A := by
  have key : ∀ A, Tower f A → Inside A B → Inside (f A) B ∨ Inside B A := by
    clear hA
    induction hB with
    | @next B hB ih =>
      intro A hA i
      rcases tower_above grow ih hA with j | j
      · rcases ih A hA j with k | k
        · exact Or.inl fun x hx => grow B x (k x hx)
        · rw [j.eq k]
          exact Or.inl fun _ hx => hx
      · exact Or.inr j
    | join C hC ih =>
      intro A hA i
      by_cases all : ∀ B, C B → Inside B A
      · exact Or.inr fun x ⟨B, hB, hx⟩ => all B hB x hx
      · obtain ⟨B, hB⟩ := Classical.not_forall.1 all
        obtain ⟨cB, nB⟩ := Classical.not_imp.1 hB
        have j : Inside A B := (tower_above grow (ih B cB) hA).resolve_right fun j =>
          nB fun x hx => j x (grow B x hx)
        exact Or.inl fun x hx => ⟨B, cB, ((ih B cB A hA j).resolve_right nB) x hx⟩
  exact (tower_above grow key hA).imp id fun j x hx => j x (grow B x hx)

/-- **A largest fine collection.** Some finite lists are called fine, among them the empty list.
Then there is a collection such that all finite lists from it are fine, and nothing can be added to
it. -/
theorem largest (Fine : List α → Prop) (none : Fine []) :
    ∃ A : α → Prop, (∀ l, (∀ x, x ∈ l → A x) → Fine l) ∧
      ∀ y, ¬ A y → ∃ l, (∀ x, x ∈ l → A x ∨ x = y) ∧ ¬ Fine l := by
  let Good : (α → Prop) → Prop := fun A => ∀ l, (∀ x, x ∈ l → A x) → Fine l
  let More : (α → Prop) → α → Prop := fun A y => ¬ A y ∧ Good fun x => A x ∨ x = y
  let f : (α → Prop) → α → Prop := fun A x => A x ∨ ∃ h : ∃ y, More A y, x = Classical.choose h
  have grow : ∀ A, Inside A (f A) := fun A x hx => Or.inl hx
  have good : ∀ A, Tower f A → Good A := by
    intro A hA
    induction hA with
    | @next A hA ih =>
      intro l hl
      by_cases h : ∃ y, More A y
      · exact (Classical.choose_spec h).2 l fun x hx => (hl x hx).imp id fun ⟨_, e⟩ => e
      · exact ih l fun x hx => (hl x hx).resolve_right fun ⟨h', _⟩ => h h'
    | join C hC ih =>
      -- A finite list from a line of collections is inside one of them.
      have one : ∀ l : List α, (∀ x, x ∈ l → ∃ A, C A ∧ A x) →
          l = [] ∨ ∃ A, C A ∧ ∀ x, x ∈ l → A x := by
        intro l
        induction l with
        | nil => exact fun _ => Or.inl rfl
        | cons a l il =>
          intro hl
          obtain ⟨A, cA, ha⟩ := hl a (List.mem_cons_self a l)
          rcases il fun x hx => hl x (List.mem_cons_of_mem a hx) with e | ⟨B, cB, hB⟩
          · refine Or.inr ⟨A, cA, fun x hx => ?_⟩
            rw [e, List.mem_singleton] at hx
            exact hx ▸ ha
          · rcases tower_line grow (hC A cA) (hC B cB) with i | i
            · refine Or.inr ⟨B, cB, fun x hx => ?_⟩
              rcases List.mem_cons.1 hx with e | h
              · exact e ▸ i a ha
              · exact hB x h
            · refine Or.inr ⟨A, cA, fun x hx => ?_⟩
              rcases List.mem_cons.1 hx with e | h
              · exact e ▸ ha
              · exact i x (hB x h)
      intro l hl
      rcases one l hl with e | ⟨A, cA, hA⟩
      · exact e ▸ none
      · exact ih A cA l hA
  have top : Tower f fun x => ∃ A, Tower f A ∧ A x := .join (Tower f) fun _ h => h
  refine ⟨_, good _ top, fun y hy => Classical.byContradiction fun no => ?_⟩
  have h : ∃ y, More (fun x => ∃ A, Tower f A ∧ A x) y :=
    ⟨y, hy, fun l hl => Classical.byContradiction fun bad => no ⟨l, hl, bad⟩⟩
  exact (Classical.choose_spec h).1 ⟨_, .next top, Or.inr ⟨h, rfl⟩⟩

end largest

/-! ### Infinitely many parts -/

section compact

variable {M : Machine I K} {read : (I → Nat) → P}

/-- The demands in the list `l` are not enough to tell the position. However many parts we look at
besides, some two legal states meet all demands and look alike there but show different positions.
The demand `(i, a)` says that part `i` is at stop `a`. -/
def Torn (M : Machine I K) (read : (I → Nat) → P) (l : List (I × Nat)) : Prop :=
  ∀ m : List I, ∃ t u, M.Legal t ∧ M.Legal u ∧ (∀ x, x ∈ l → t x.1 = x.2 ∧ u x.1 = x.2) ∧
    (∀ i, i ∈ m → t i = u i) ∧ read t ≠ read u

/-- **A lost state.** Take a machine with any number of parts, finite or infinite, each with
finitely many stops, and with any number of rules about finitely many parts each. If no finite
list of parts decides the position in all legal states, then there is a legal state in which no
look at finitely many parts tells the position. -/
theorem lost {stops : I → Nat} (ends : ∀ s, M.Legal s → ∀ i, s i < stops i)
    (none : ∀ l, ¬ M.Decides read l) : ∃ s, M.Legal s ∧ ¬ M.Seen read s := by
  have start : Torn M read [] := by
    intro m
    apply Classical.byContradiction
    intro no
    refine none m fun t u lt lu tu => Classical.byContradiction fun ne => no ?_
    exact ⟨t, u, lt, lu, fun x h => absurd h (List.not_mem_nil x), tu, ne⟩
  obtain ⟨A, fine, full⟩ := largest (Torn M read) start
  -- The collection makes a demand on every part.
  have every : ∀ i, ∃ a, A (i, a) := by
    intro i
    apply Classical.byContradiction
    intro no
    have collect : ∀ n, ∃ (l : List (I × Nat)) (m : List I), (∀ x, x ∈ l → A x) ∧
        ∀ t u, M.Legal t → M.Legal u → (∀ x, x ∈ l → t x.1 = x.2 ∧ u x.1 = x.2) →
          (∀ j, j ∈ m → t j = u j) → t i = u i → t i < n → read t = read u := by
      intro n
      induction n with
      | zero => exact ⟨[], [], fun x h => absurd h (List.not_mem_nil x),
          fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ n ih =>
        obtain ⟨l, m, hl, h⟩ := ih
        obtain ⟨l', hl', bad⟩ := full (i, n) fun h => no ⟨n, h⟩
        obtain ⟨m', hm'⟩ := Classical.not_forall.1 bad
        open Classical in
        refine ⟨l ++ l'.filter fun x => decide (A x), m ++ m', ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.1 hx with h | h
          · exact hl x h
          · exact of_decide_eq_true (List.mem_filter.1 h).2
        · intro t u lt lu sat same ti small
          by_cases e : t i = n
          · apply Classical.byContradiction
            intro ne
            refine hm' ⟨t, u, lt, lu, fun x hx => ?_,
              fun j hj => same j (List.mem_append.2 (Or.inr hj)), ne⟩
            by_cases ax : A x
            · exact sat x (List.mem_append.2 (Or.inr
                (List.mem_filter.2 ⟨hx, decide_eq_true ax⟩)))
            · rw [(hl' x hx).resolve_left ax]
              exact ⟨e, ti.symm.trans e⟩
          · exact h t u lt lu (fun x hx => sat x (List.mem_append.2 (Or.inl hx)))
              (fun j hj => same j (List.mem_append.2 (Or.inl hj))) ti (by omega)
    obtain ⟨l, m, hl, h⟩ := collect (stops i)
    obtain ⟨t, u, lt, lu, sat, same, ne⟩ := fine l hl (i :: m)
    exact ne (h t u lt lu sat (fun j hj => same j (List.mem_cons_of_mem i hj))
      (same i (List.mem_cons_self i m)) (ends t lt i))
  -- These demands describe the lost state.
  let s : I → Nat := fun i => Classical.choose (every i)
  have near : ∀ l : List I, ∃ t u, M.Legal t ∧ M.Legal u ∧ (∀ i, i ∈ l → t i = s i) ∧
      (∀ i, i ∈ l → u i = s i) ∧ read t ≠ read u := by
    intro l
    obtain ⟨t, u, lt, lu, sat, _, ne⟩ := fine (l.map fun i => (i, s i)) (fun x hx => by
      obtain ⟨i, _, e⟩ := List.mem_map.1 hx
      exact e ▸ Classical.choose_spec (every i)) []
    exact ⟨t, u, lt, lu, fun i hi => (sat (i, s i) (List.mem_map.2 ⟨i, hi, rfl⟩)).1,
      fun i hi => (sat (i, s i) (List.mem_map.2 ⟨i, hi, rfl⟩)).2, ne⟩
  refine ⟨s, fun k => ?_, fun ⟨l, hl⟩ => ?_⟩
  · obtain ⟨t, _, lt, _, st, _⟩ := near (M.parts k)
    exact M.only k t s st (lt k)
  · obtain ⟨t, u, lt, lu, st, su, ne⟩ := near l
    exact ne ((hl t lt st).trans (hl u lu su).symm)

/-- **Finitely many parts decide.** If the position can be told in every legal state by a look at
finitely many parts, then one finite list of parts tells it in all legal states. -/
theorem window {stops : I → Nat} (ends : ∀ s, M.Legal s → ∀ i, s i < stops i)
    (see : ∀ s, M.Legal s → M.Seen read s) : ∃ l : List I, M.Decides read l := by
  apply Classical.byContradiction
  intro no
  obtain ⟨s, ls, bad⟩ := lost ends fun l h => no ⟨l, h⟩
  exact bad (see s ls)

/-- The number of ways to put the parts in the list `l` on their stops. -/
def ways (stops : I → Nat) : List I → Nat
  | [] => 1
  | i :: l => stops i * ways stops l

theorem ways_two : ∀ l : List I, ways (fun _ => 2) l = 2 ^ l.length
  | [] => rfl
  | i :: l => by rw [ways, ways_two l, List.length_cons, Nat.pow_succ, Nat.mul_comm]

/-- When the parts in `l` decide the position, only few positions are shown. -/
theorem few_shown {stops : I → Nat} : ∀ (l : List I) (L : (I → Nat) → Prop),
    (∀ s, L s → ∀ i, i ∈ l → s i < stops i) →
    (∀ s t, L s → L t → (∀ i, i ∈ l → s i = t i) → read s = read t) →
    ∃ ps : List P, ps.length ≤ ways stops l ∧ ∀ p, p ∈ ps ↔ ∃ s, L s ∧ read s = p
  | [], L, _, same => by
    by_cases some : ∃ s, L s
    · obtain ⟨s, hs⟩ := some
      refine ⟨[read s], Nat.le_refl 1, fun p => ?_⟩
      rw [List.mem_singleton]
      exact ⟨fun e => ⟨s, hs, e.symm⟩, fun ⟨t, ht, e⟩ =>
        e.symm.trans (same t s ht hs fun i h => absurd h (List.not_mem_nil i))⟩
    · exact ⟨[], Nat.zero_le _, fun p => ⟨fun h => absurd h (List.not_mem_nil p),
        fun ⟨s, hs, _⟩ => absurd ⟨s, hs⟩ some⟩⟩
  | i :: l, L, ends, same => by
    have upto : ∀ n, ∃ ps : List P, ps.length ≤ n * ways stops l ∧
        ∀ p, p ∈ ps ↔ ∃ s, L s ∧ s i < n ∧ read s = p := by
      intro n
      induction n with
      | zero => exact ⟨[], Nat.zero_le _, fun p => ⟨fun h => absurd h (List.not_mem_nil p),
          fun ⟨_, _, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩⟩
      | succ n ih =>
        obtain ⟨ps, size, h⟩ := ih
        obtain ⟨qs, size', h'⟩ := few_shown l (fun s => L s ∧ s i = n)
          (fun s hs j hj => ends s hs.1 j (List.mem_cons_of_mem i hj))
          fun s t hs ht st => same s t hs.1 ht.1 fun j hj => by
            rcases List.mem_cons.1 hj with e | e
            · rw [e, hs.2, ht.2]
            · exact st j e
        refine ⟨ps ++ qs, ?_, fun p => ?_⟩
        · rw [List.length_append, Nat.succ_mul]
          exact Nat.add_le_add size size'
        · rw [List.mem_append, h, h']
          constructor
          · rintro (⟨s, hs, small, e⟩ | ⟨s, ⟨hs, small⟩, e⟩)
            · exact ⟨s, hs, by omega, e⟩
            · exact ⟨s, hs, by omega, e⟩
          · intro ⟨s, hs, small, e⟩
            by_cases last : s i = n
            · exact Or.inr ⟨s, ⟨hs, last⟩, e⟩
            · exact Or.inl ⟨s, hs, by omega, e⟩
    obtain ⟨ps, size, h⟩ := upto (stops i)
    refine ⟨ps, size, fun p => (h p).trans ⟨fun ⟨s, hs, _, e⟩ => ⟨s, hs, e⟩,
      fun ⟨s, hs, e⟩ => ⟨s, hs, ends s hs i (List.mem_cons_self i l), e⟩⟩⟩

/-- **Infinitely many parts are not enough for an infinite puzzle.** Take a machine with any number
of parts, each with finitely many stops, and with any number of rules about finitely many parts
each. Suppose that the position can be told in every legal state by a look at finitely many parts.
Which parts we have to look at may depend on the state. Then a finite list of parts decides the
position, and the machine shows at most as many positions as there are ways to set these parts. -/
theorem finitely_many {stops : I → Nat} (ends : ∀ s, M.Legal s → ∀ i, s i < stops i)
    (see : ∀ s, M.Legal s → M.Seen read s) :
    ∃ l : List I, M.Decides read l ∧
      ∃ ps : List P, ps.length ≤ ways stops l ∧ ∀ s, M.Legal s → read s ∈ ps := by
  obtain ⟨l, hl⟩ := window ends see
  obtain ⟨ps, size, h⟩ := few_shown l M.Legal (fun s ls i _ => ends s ls i) hl
  exact ⟨l, hl, ps, size, fun s ls => (h _).2 ⟨s, ls, rfl⟩⟩

/-- **An infinite puzzle needs an endless part.** If a machine shows infinitely many positions and
each of them can be told by a look at finitely many parts, then some part has legal states as far
out on its rail as we like. -/
theorem endless_part_needed (see : ∀ s, M.Legal s → M.Seen read s)
    (many : ∀ ps : List P, ∃ s, M.Legal s ∧ read s ∉ ps) :
    ∃ i, ∀ n, ∃ s, M.Legal s ∧ n ≤ s i := by
  apply Classical.byContradiction
  intro no
  have bound : ∀ i, ∃ n, ∀ s, M.Legal s → s i < n := by
    intro i
    apply Classical.byContradiction
    intro h
    refine no ⟨i, fun n => Classical.byContradiction fun h' => h ⟨n, fun s ls => ?_⟩⟩
    exact Nat.lt_of_not_le fun le => h' ⟨s, ls, le⟩
  obtain ⟨_, _, ps, _, h⟩ := finitely_many (stops := fun i => Classical.choose (bound i))
    (fun s ls i => Classical.choose_spec (bound i) s ls) see
  obtain ⟨s, ls, hs⟩ := many ps
  exact hs (h s ls)

end compact

/-! ### When a machine is a puzzle -/

/-- **The machine is the puzzle.** Every position can be shown. Between any two good states there
is a play that changes the reading exactly `k` times if and only if the puzzle has a solution with
exactly `k` moves. -/
structure Plays (good : S → Prop) (step : S → S → Prop) (read : S → P) (Z : Puzzle P) :
    Prop where
  shows : ∀ p, ∃ s, good s ∧ read s = p
  same : ∀ k s t, good s → good t → (Run step read s k t ↔ Z.Route (read s) k (read t))

section run

variable {step : S → S → Prop} {read : S → P} {a b c : S} {k l : Nat}

theorem Run.trans (p : Run step read a k b) (q : Run step read b l c) :
    Run step read a (k + l) c := by
  induction q with
  | stay => exact p
  | still _ h e ih => exact .still ih h e
  | turn _ h e ih => exact .turn ih h e

/-- If every step can be made backwards, then every play can be. -/
theorem Run.back (fair : ∀ a b, step a b → step b a) (p : Run step read a k b) :
    Run step read b k a := by
  induction p with
  | stay => exact .stay
  | still _ h e ih =>
    have q := (Run.still .stay (fair _ _ h) e.symm).trans ih
    rwa [Nat.zero_add] at q
  | turn _ h e ih =>
    have q := (Run.turn .stay (fair _ _ h) fun c => e c.symm).trans ih
    rwa [Nat.zero_add, Nat.add_comm] at q

theorem Run.stays {good : S → Prop} (keep : ∀ s t, good s → step s t → good t)
    (p : Run step read a k b) (ha : good a) : good b := by
  induction p with
  | stay => exact ha
  | still _ h _ ih => exact keep _ _ ih h
  | turn _ h _ ih => exact keep _ _ ih h

/-- A play without a change of the reading shows one position. -/
theorem Run.same (p : Run step read a k b) : k = 0 → read b = read a := by
  induction p with
  | stay => exact fun _ => rfl
  | still _ _ e ih => exact fun z => e.trans (ih z)
  | turn _ _ _ _ => exact fun z => absurd z (Nat.succ_ne_zero _)

/-- A walk along a row of states that all show the same position. -/
theorem glide (fair : ∀ a b, step a b → step b a) (f : Nat → S) {lo hi : Nat}
    (h : ∀ i, lo ≤ i → i < hi → step (f i) (f (i + 1)) ∧ read (f (i + 1)) = read (f i))
    {x y : Nat} (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) : Run step read (f x) 0 (f y) := by
  have up : ∀ d x, lo ≤ x → x + d ≤ hi → Run step read (f x) 0 (f (x + d)) := by
    intro d
    induction d with
    | zero => exact fun _ _ _ => .stay
    | succ d ih =>
      intro x hx hd
      obtain ⟨s, e⟩ := h (x + d) (by omega) (by omega)
      exact .still (ih x hx (by omega)) s e
  by_cases le : x ≤ y
  · obtain ⟨d, e⟩ := Nat.le.dest le
    subst e
    exact up d x hx.1 hy.2
  · obtain ⟨d, e⟩ := Nat.le.dest (Nat.le_of_not_le le)
    subst e
    exact (up d y hy.1 hx.2).back fair

end run

/-- How we show that a machine is a puzzle. Every step keeps the position or makes a move. All
states that show one position are joined by hidden steps. And every move can be made somewhere. -/
theorem plays_of {good : S → Prop} {step : S → S → Prop} {read : S → P} {Z : Puzzle P}
    (keep : ∀ s t, good s → step s t → good t) (shows : ∀ p, ∃ s, good s ∧ read s = p)
    (sound : ∀ s t, good s → step s t → read t = read s ∨ Z.move (read s) (read t))
    (joined : ∀ s t, good s → good t → read s = read t → Run step read s 0 t)
    (moves : ∀ p q, Z.move p q → ∃ s t, good s ∧ good t ∧ read s = p ∧ read t = q ∧
      Run step read s 1 t) : Plays good step read Z := by
  refine ⟨shows, fun k s t hs ht => ⟨fun p => ?_, fun r => ?_⟩⟩
  · clear ht
    induction p with
    | stay => exact .stay
    | still p h e ih => exact e ▸ ih
    | turn p h e ih => exact .move ih ((sound _ _ (p.stays keep hs) h).resolve_left e)
  · have all : ∀ {k q}, Z.Route (read s) k q → ∀ t, good t → read t = q → Run step read s k t := by
      intro k q r
      induction r with
      | stay => exact fun t ht e => joined s t hs ht e.symm
      | @move k q r _ m ih =>
        intro t ht e
        obtain ⟨a, b, ha, hb, ea, eb, go⟩ := moves q r m
        exact ((ih a ha ea).trans go).trans (joined b t hb ht (eb.trans e.symm))
    exact all r t ht rfl

theorem slide_symm {s t : I → Nat} (h : Slide s t) : Slide t s := by
  obtain ⟨i, move, rest⟩ := h
  exact ⟨i, move.symm, fun j hj => (rest j hj).symm⟩

theorem step_symm {M : Machine I K} (s t : I → Nat) (h : M.Step s t) : M.Step t s :=
  ⟨h.2.1, h.1, slide_symm h.2.2⟩

theorem step_keep {M : Machine I K} (s t : I → Nat) (_ : M.Legal s) (h : M.Step s t) :
    M.Legal t := h.2.1

/-- **A machine without a one-way part can only be a puzzle with reversible moves.** -/
theorem reversible_of_plays {good : S → Prop} {step : S → S → Prop} {read : S → P} {Z : Puzzle P}
    (fair : ∀ a b, step a b → step b a) (T : Plays good step read Z) : Z.Reversible := by
  intro p q pq
  obtain ⟨s, hs, rfl⟩ := T.shows p
  obtain ⟨t, ht, rfl⟩ := T.shows q
  have back := (T.same 1 t s ht hs).1 (((T.same 1 s t hs ht).2 (.move .stay pq)).back fair)
  cases back with
  | move r m =>
    cases r
    exact m

/-! ### Two endless parts -/

/-- Three parts. Two of them carry positions, and the pin tells which one is shown. -/
inductive Three
  | first
  | second
  | pin

/-- The machine with three parts. The position `p` belongs to the stop `2 * spot p` of both
sliders. While the pin is at stop 0 we read the first slider, and the second one is free. While
the pin is at stop 3 we read the second slider, and the first one is free. In between the pin
needs a hole. There is a hole for two equal positions and for two positions that are joined by a
move. At stop 1 we still read the first slider and at stop 2 the second one. The stops of the
sliders are those that `R` allows. -/
def drilled (R : Nat → Prop) (spot : P → Nat) (Z : Puzzle P) : Machine Three Unit where
  parts _ := [.first, .second, .pin]
  ok _ s := (R (s .first) ∧ R (s .second)) ∧
    ((s .pin = 0 ∧ ∃ p, s .first = 2 * spot p) ∨
      ((s .pin = 1 ∨ s .pin = 2) ∧ ∃ p q, s .first = 2 * spot p ∧ s .second = 2 * spot q ∧
        (p = q ∨ Z.move p q)) ∨
      (s .pin = 3 ∧ ∃ q, s .second = 2 * spot q))
  only _ s t h ok := by
    have e : s = t := funext fun i => h i (by cases i <;> simp)
    exact e ▸ ok

open Classical in
/-- The position that belongs to a stop. -/
noncomputable def named (spot : P → Nat) (start : P) (n : Nat) : P :=
  if h : ∃ p, n = 2 * spot p then Classical.choose h else start

theorem named_spot {spot : P → Nat} (inj : ∀ p q, spot p = spot q → p = q) (start p : P) :
    named spot start (2 * spot p) = p := by
  have h : ∃ q, 2 * spot p = 2 * spot q := ⟨p, rfl⟩
  have e : named spot start (2 * spot p) = Classical.choose h := dif_pos h
  rw [e]
  exact (inj _ _ (by have := Classical.choose_spec h; omega)).symm

/-- The position that the three parts show. -/
noncomputable def drilledRead (spot : P → Nat) (start : P) (s : Three → Nat) : P :=
  named spot start (if s .pin ≤ 1 then s .first else s .second)

/-- A state given by the three stops. -/
def three (x y k : Nat) : Three → Nat
  | .first => x
  | .second => y
  | .pin => k

theorem three_eq (s : Three → Nat) : s = three (s .first) (s .second) (s .pin) := by
  funext i
  cases i <;> rfl

/-- **Three parts are every puzzle with reversible moves.** The positions are numbered by `spot`.
All stops up to `2 * spot p` have to be there for every position `p`. -/
theorem drilled_plays {R : Nat → Prop} (down : ∀ n, R (n + 1) → R n) {spot : P → Nat}
    (inj : ∀ p q, spot p = spot q → p = q) (room : ∀ p, R (2 * spot p)) (start : P)
    {Z : Puzzle P} (rev : Z.Reversible) :
    Plays (drilled R spot Z).Legal (drilled R spot Z).Step (drilledRead spot start) Z := by
  have read0 : ∀ p y k, k ≤ 1 → drilledRead spot start (three (2 * spot p) y k) = p := by
    intro p y k hk
    show named spot start (if k ≤ 1 then 2 * spot p else y) = p
    rw [if_pos hk, named_spot inj]
  have read2 : ∀ q x k, 1 < k → drilledRead spot start (three x (2 * spot q) k) = q := by
    intro q x k hk
    show named spot start (if k ≤ 1 then x else 2 * spot q) = q
    rw [if_neg (by omega), named_spot inj]
  have low : ∀ {m n}, m ≤ n → R n → R m := by
    intro m n le
    obtain ⟨d, e⟩ := Nat.le.dest le
    subst e
    induction d with
    | zero => exact id
    | succ d ih => exact fun h => ih (by omega) (down _ h)
  have legal0 : ∀ p y, R y → (drilled R spot Z).Legal (three (2 * spot p) y 0) :=
    fun p y hy _ => ⟨⟨room p, hy⟩, Or.inl ⟨rfl, p, rfl⟩⟩
  have legal3 : ∀ q x, R x → (drilled R spot Z).Legal (three x (2 * spot q) 3) :=
    fun q x hx _ => ⟨⟨hx, room q⟩, Or.inr (Or.inr ⟨rfl, q, rfl⟩)⟩
  have legal1 : ∀ p q k, k = 1 ∨ k = 2 → p = q ∨ Z.move p q →
      (drilled R spot Z).Legal (three (2 * spot p) (2 * spot q) k) :=
    fun p q k hk h _ => ⟨⟨room p, room q⟩, Or.inr (Or.inl ⟨hk, p, q, rfl, rfl, h⟩)⟩
  have pin : ∀ x y k, Slide (three x y k) (three x y (k + 1)) := fun x y k =>
    ⟨.pin, Or.inl rfl, fun j hj => by cases j <;> first | rfl | exact absurd rfl hj⟩
  -- The slider that is not shown can go anywhere.
  have free2 : ∀ p y y', R y → R y' → Run (drilled R spot Z).Step (drilledRead spot start)
      (three (2 * spot p) y 0) 0 (three (2 * spot p) y' 0) := by
    intro p y y' hy hy'
    have hm : R (max y y') := by
      rcases Nat.le_total y y' with h | h
      · rw [Nat.max_eq_right h]; exact hy'
      · rw [Nat.max_eq_left h]; exact hy
    refine glide step_symm (fun n => three (2 * spot p) n 0) (lo := 0) (hi := max y y')
      (fun i _ hi => ⟨⟨legal0 p i (low (by omega) hm), legal0 p _ (low (by omega) hm), .second,
        Or.inl rfl, fun j hj => by cases j <;> first | rfl | exact absurd rfl hj⟩, ?_⟩)
      (by omega) (by omega)
    rw [read0 _ _ _ (by omega), read0 _ _ _ (by omega)]
  have free1 : ∀ q x x', R x → R x' → Run (drilled R spot Z).Step (drilledRead spot start)
      (three x (2 * spot q) 3) 0 (three x' (2 * spot q) 3) := by
    intro q x x' hx hx'
    have hm : R (max x x') := by
      rcases Nat.le_total x x' with h | h
      · rw [Nat.max_eq_right h]; exact hx'
      · rw [Nat.max_eq_left h]; exact hx
    refine glide step_symm (fun n => three n (2 * spot q) 3) (lo := 0) (hi := max x x')
      (fun i _ hi => ⟨⟨legal3 q i (low (by omega) hm), legal3 q _ (low (by omega) hm), .first,
        Or.inl rfl, fun j hj => by cases j <;> first | rfl | exact absurd rfl hj⟩, ?_⟩)
      (by omega) (by omega)
    rw [read2 _ _ _ (by omega), read2 _ _ _ (by omega)]
  have step01 : ∀ p q, p = q ∨ Z.move p q → Run (drilled R spot Z).Step (drilledRead spot start)
      (three (2 * spot p) (2 * spot q) 0) 0 (three (2 * spot p) (2 * spot q) 1) := fun p q h =>
    .still .stay ⟨legal0 p _ (room q), legal1 p q 1 (Or.inl rfl) h, pin _ _ _⟩
      (by rw [read0 _ _ _ (by omega), read0 _ _ _ (by omega)])
  have step23 : ∀ p q, p = q ∨ Z.move p q → Run (drilled R spot Z).Step (drilledRead spot start)
      (three (2 * spot p) (2 * spot q) 2) 0 (three (2 * spot p) (2 * spot q) 3) := fun p q h =>
    .still .stay ⟨legal1 p q 2 (Or.inr rfl) h, legal3 q _ (room p), pin _ _ _⟩
      (by rw [read2 _ _ _ (by omega), read2 _ _ _ (by omega)])
  -- Every legal state can be brought to rest.
  have rest : ∀ s, (drilled R spot Z).Legal s → ∃ p, drilledRead spot start s = p ∧
      Run (drilled R spot Z).Step (drilledRead spot start) s 0
        (three (2 * spot p) (2 * spot p) 0) := by
    intro s ls
    have e := three_eq s
    obtain ⟨⟨r1, r2⟩, h⟩ := ls ()
    have tail : ∀ q x, R x → Run (drilled R spot Z).Step (drilledRead spot start)
        (three x (2 * spot q) 3) 0 (three (2 * spot q) (2 * spot q) 0) := fun q x hx => by
      have mid : Run (drilled R spot Z).Step (drilledRead spot start)
          (three (2 * spot q) (2 * spot q) 1) 0 (three (2 * spot q) (2 * spot q) 2) :=
        .still .stay ⟨legal1 q q 1 (Or.inl rfl) (Or.inl rfl), legal1 q q 2 (Or.inr rfl)
          (Or.inl rfl), pin _ _ _⟩
          (by rw [read0 q _ 1 (by omega), read2 q _ 2 (by omega)])
      exact (free1 q x _ hx (room q)).trans
        ((((step01 q q (Or.inl rfl)).trans mid).trans (step23 q q (Or.inl rfl))).back step_symm)
    rcases h with ⟨k, p, hx⟩ | ⟨k, p, q, hx, hy, h⟩ | ⟨k, q, hy⟩
    · rw [hx, k] at e
      refine ⟨p, by rw [e, read0 _ _ _ (by omega)], ?_⟩
      rw [e]
      exact free2 p _ _ r2 (room p)
    · rw [hx, hy] at e
      rcases k with k | k
      · rw [k] at e
        refine ⟨p, by rw [e, read0 _ _ _ (by omega)], ?_⟩
        rw [e]
        exact ((step01 p q h).back step_symm).trans (free2 p _ _ (room q) (room p))
      · rw [k] at e
        refine ⟨q, by rw [e, read2 _ _ _ (by omega)], ?_⟩
        rw [e]
        exact (step23 p q h).trans (tail q _ (room p))
    · rw [hy, k] at e
      refine ⟨q, by rw [e, read2 _ _ _ (by omega)], ?_⟩
      rw [e]
      exact tail q _ r1
  refine plays_of step_keep ?_ ?_ ?_ ?_
  · exact fun p => ⟨_, legal0 p _ (room p), read0 p _ 0 (by omega)⟩
  · -- A single step keeps the position or makes a move.
    intro s t _ ⟨ls, lt, i, move, rest⟩
    have es := three_eq s
    have et := three_eq t
    obtain ⟨_, hs⟩ := ls ()
    obtain ⟨_, ht⟩ := lt ()
    have pinned : i ≠ .pin → s .pin = t .pin := fun h => (rest .pin fun e => h e.symm).symm
    rcases hs with ⟨k, p, hx⟩ | ⟨k, p, q, hx, hy, h⟩ | ⟨k, q, hy⟩
    · -- The pin is at stop 0.
      rw [hx, k] at es
      left
      have same : t .first = s .first ∧ t .pin ≤ 1 := by
        cases i with
        | pin => exact ⟨rest _ (by simp), by omega⟩
        | second => exact ⟨rest _ (by simp), by have := pinned (by simp); omega⟩
        | first =>
          have e := pinned (by simp)
          rcases ht with ⟨_, p', hx'⟩ | ⟨k', _⟩ | ⟨k', _⟩ <;> omega
      rw [et, same.1, hx, es, read0 _ _ _ same.2, read0 _ _ _ (by omega)]
    · rcases k with k | k
      · -- The pin is at stop 1.
        rw [hx, hy, k] at es
        cases i with
        | first =>
          have e := pinned (by simp)
          rcases ht with ⟨k', _⟩ | ⟨_, p', _, hx', _⟩ | ⟨k', _⟩ <;> omega
        | second =>
          have e := pinned (by simp)
          rcases ht with ⟨k', _⟩ | ⟨_, _, q', _, hy', _⟩ | ⟨k', _⟩ <;> omega
        | pin =>
          have ex := rest .first (by simp)
          have ey := rest .second (by simp)
          rw [ex, ey, hx, hy] at et
          by_cases low : t .pin ≤ 1
          · left
            rw [et, es, read0 _ _ _ low, read0 _ _ _ (by omega)]
          · rw [et, es, read2 _ _ _ (by omega), read0 _ _ _ (by omega)]
            exact h.imp Eq.symm id
      · -- The pin is at stop 2.
        rw [hx, hy, k] at es
        cases i with
        | first =>
          have e := pinned (by simp)
          rcases ht with ⟨k', _⟩ | ⟨_, p', _, hx', _⟩ | ⟨k', _⟩ <;> omega
        | second =>
          have e := pinned (by simp)
          rcases ht with ⟨k', _⟩ | ⟨_, _, q', _, hy', _⟩ | ⟨k', _⟩ <;> omega
        | pin =>
          have ex := rest .first (by simp)
          have ey := rest .second (by simp)
          rw [ex, ey, hx, hy] at et
          by_cases low : t .pin ≤ 1
          · rw [et, es, read0 _ _ _ low, read2 _ _ _ (by omega)]
            exact h.imp id (rev _ _)
          · left
            rw [et, es, read2 _ _ _ (by omega), read2 _ _ _ (by omega)]
    · -- The pin is at stop 3.
      rw [hy, k] at es
      left
      have same : t .second = s .second ∧ 1 < t .pin := by
        cases i with
        | pin => exact ⟨rest _ (by simp), by omega⟩
        | first => exact ⟨rest _ (by simp), by have := pinned (by simp); omega⟩
        | second =>
          have e := pinned (by simp)
          rcases ht with ⟨k', _⟩ | ⟨k', _⟩ | ⟨_, q', hy'⟩ <;> omega
      rw [et, same.1, hy, es, read2 _ _ _ same.2, read2 _ _ _ (by omega)]
  · intro s t ls lt e
    obtain ⟨p, hp, go⟩ := rest s ls
    obtain ⟨q, hq, go'⟩ := rest t lt
    have pq : p = q := hp.symm.trans (e.trans hq)
    subst pq
    exact go.trans (go'.back step_symm)
  · intro p q m
    refine ⟨_, _, legal1 p q 1 (Or.inl rfl) (Or.inr m), legal1 p q 2 (Or.inr rfl) (Or.inr m),
      read0 _ _ _ (by omega), read2 _ _ _ (by omega), ?_⟩
    refine .turn .stay ⟨legal1 p q 1 (Or.inl rfl) (Or.inr m), legal1 p q 2 (Or.inr rfl)
      (Or.inr m), pin _ _ _⟩ ?_
    rw [read0 p _ 1 (by omega), read2 q _ 2 (by omega)]
    exact fun e => Z.changes p (by rw [e] at m; exact m)

/-! ### One endless part -/

/-- **The positions lie along an endless road.** At every place `z` of the road there are at most
`w` positions, the list `here z`. Each position covers one stretch of the road without a gap. And
whenever a move joins two positions, they are both present at some place. -/
structure Road (Z : Puzzle P) (w : Nat) (here : Nat → List P) : Prop where
  few : ∀ z, (here z).length ≤ w
  all : ∀ p, ∃ z, p ∈ here z
  stretch : ∀ p a b c, a ≤ b → b ≤ c → p ∈ here a → p ∈ here c → p ∈ here b
  meet : ∀ p q, Z.move p q → ∃ z, p ∈ here z ∧ q ∈ here z

section needed

variable {good : S → Prop} {step : S → S → Prop} {read : S → P} {rail : S → Nat} {s t : S}
  {k : Nat}

/-- On the way the rail passes every stop in between. -/
theorem Run.pass (keep : ∀ s t, good s → step s t → good t)
    (near : ∀ s t, step s t → rail t ≤ rail s + 1) (p : Run step read s k t) (hs : good s)
    {b : Nat} (lo : rail s ≤ b) : k = 0 → b ≤ rail t →
      ∃ r, good r ∧ rail r = b ∧ read r = read s := by
  induction p with
  | stay => exact fun _ hi => ⟨s, hs, Nat.le_antisymm lo hi, rfl⟩
  | @still k c d p h e ih =>
    intro z hi
    by_cases early : b ≤ rail c
    · exact ih z early
    · have := near c d h
      exact ⟨d, keep c d (p.stays keep hs) h, by omega, e.trans (p.same z)⟩
  | turn _ _ _ _ => exact fun z => absurd z (Nat.succ_ne_zero _)

/-- A play with one change of the reading has a step at which it happens. -/
theorem Run.change (keep : ∀ s t, good s → step s t → good t) (p : Run step read s k t)
    (hs : good s) : k = 1 → ∃ a b, good a ∧ good b ∧ step a b ∧ read a = read s ∧
      read b = read t := by
  induction p with
  | stay => exact fun z => absurd z (Nat.zero_ne_one)
  | still _ _ e ih =>
    intro z
    obtain ⟨a, b, ga, gb, ab, ea, eb⟩ := ih z
    exact ⟨a, b, ga, gb, ab, ea, eb.trans e.symm⟩
  | @turn k c d p h _ _ =>
    exact fun z => ⟨c, d, p.stays keep hs, keep c d (p.stays keep hs) h, h,
      p.same (by omega), rfl⟩

/-- **What one endless part can't do.** Take any machine in which only one part has endlessly many
stops, and in which at most `N` positions are shown for each stop of this part. It may have one-way
parts. If it is the puzzle `Z`, then the positions of `Z` lie along an endless road with at most
`2 * N` positions at each place. -/
theorem road_of_rail (keep : ∀ s t, good s → step s t → good t)
    (near : ∀ s t, step s t → rail t ≤ rail s + 1 ∧ rail s ≤ rail t + 1) {N : Nat}
    (few : ∀ z, ∃ ps : List P, ps.length ≤ N ∧
      ∀ p, p ∈ ps ↔ ∃ s, (good s ∧ rail s = z) ∧ read s = p)
    {Z : Puzzle P} (T : Plays good step read Z) : ∃ here, Road Z (2 * N) here := by
  let shown : Nat → List P := fun z => Classical.choose (few z)
  have size : ∀ z, (shown z).length ≤ N := fun z => (Classical.choose_spec (few z)).1
  have mem : ∀ z p, p ∈ shown z ↔ ∃ s, (good s ∧ rail s = z) ∧ read s = p := fun z =>
    (Classical.choose_spec (few z)).2
  have both : ∀ z p, p ∈ shown z ++ shown (z + 1) ↔
      ∃ s, good s ∧ (rail s = z ∨ rail s = z + 1) ∧ read s = p := by
    intro z p
    rw [List.mem_append, mem, mem]
    constructor
    · rintro (⟨s, ⟨hs, e⟩, r⟩ | ⟨s, ⟨hs, e⟩, r⟩)
      · exact ⟨s, hs, Or.inl e, r⟩
      · exact ⟨s, hs, Or.inr e, r⟩
    · intro ⟨s, hs, e, r⟩
      exact e.imp (fun e => ⟨s, ⟨hs, e⟩, r⟩) (fun e => ⟨s, ⟨hs, e⟩, r⟩)
  refine ⟨fun z => shown z ++ shown (z + 1), fun z => ?_, fun p => ?_, ?_, ?_⟩
  · rw [List.length_append]
    have := size z
    have := size (z + 1)
    omega
  · obtain ⟨s, hs, e⟩ := T.shows p
    exact ⟨rail s, (both _ p).2 ⟨s, hs, Or.inl rfl, e⟩⟩
  · intro p a b c ab bc ha hc
    obtain ⟨s, hs, ra, es⟩ := (both a p).1 ha
    obtain ⟨t, ht, rc, et⟩ := (both c p).1 hc
    refine (both b p).2 ?_
    by_cases lo : rail s ≤ b
    · have play := (T.same 0 s t hs ht).2 (by rw [es, et]; exact .stay)
      obtain ⟨r, hr, rb, er⟩ := play.pass keep (fun s t h => (near s t h).1) hs lo rfl (by omega)
      exact ⟨r, hr, Or.inl rb, er.trans es⟩
    · exact ⟨s, hs, Or.inr (by omega), es⟩
  · intro p q m
    obtain ⟨s, hs, es⟩ := T.shows p
    obtain ⟨t, ht, et⟩ := T.shows q
    have play := (T.same 1 s t hs ht).2 (by rw [es, et]; exact .move .stay m)
    obtain ⟨a, b, ha, hb, ab, ea, eb⟩ := play.change keep hs rfl
    have := near a b ab
    by_cases le : rail a ≤ rail b
    · exact ⟨rail a, (both _ p).2 ⟨a, ha, Or.inl rfl, ea.trans es⟩,
        (both _ q).2 ⟨b, hb, by omega, eb.trans et⟩⟩
    · exact ⟨rail b, (both _ p).2 ⟨a, ha, by omega, ea.trans es⟩,
        (both _ q).2 ⟨b, hb, Or.inl rfl, eb.trans et⟩⟩

end needed

/-- **One endless part needs a road.** Take a machine with finitely many parts such that only the
part `rail` may be endless. Its rules may be about all parts at once. If it is the puzzle `Z`, then
the positions of `Z` lie along a road. The number of positions at each place is at most twice the
number of ways to set the other parts. -/
theorem road_needed {M : Machine I K} {read : (I → Nat) → P} {Z : Puzzle P} {rail : I}
    {others : List I} (rest : ∀ i, i ≠ rail → i ∈ others) {stops : I → Nat}
    (ends : ∀ s, M.Legal s → ∀ i, i ∈ others → s i < stops i)
    (T : Plays M.Legal M.Step read Z) : ∃ here, Road Z (2 * ways stops others) here := by
  refine road_of_rail (rail := fun s => s rail) step_keep ?_ (fun z => ?_) T
  · intro s t ⟨_, _, i, move, same⟩
    by_cases e : rail = i
    · subst e
      show t rail ≤ s rail + 1 ∧ s rail ≤ t rail + 1
      omega
    · have := same rail e
      show t rail ≤ s rail + 1 ∧ s rail ≤ t rail + 1
      omega
  · refine few_shown others (fun s => M.Legal s ∧ s rail = z) (fun s hs => ends s hs.1)
      fun s t hs ht same => congrArg read (funext fun i => ?_)
    by_cases e : i = rail
    · rw [e, hs.2, ht.2]
    · exact same i (rest i e)

/-! ### What has no road -/

/-- Infinitely many different things don't fit in a finite list. -/
theorem no_list {α : Type} : ∀ (l : List α) (f : Nat → α), (∀ m n, f m = f n → m = n) →
    ¬ ∀ n, f n ∈ l
  | [], _, _, h => List.not_mem_nil _ (h 0)
  | a :: l, f, inj, h => by
    by_cases some : ∃ m, f m = a
    · obtain ⟨m, hm⟩ := some
      refine no_list l (fun n => f (n + m + 1)) (fun i j e => ?_) fun n => ?_
      · have := inj _ _ e
        omega
      · refine (List.mem_cons.1 (h (n + m + 1))).resolve_left fun e => ?_
        have := inj _ _ (e.trans hm.symm)
        omega
    · exact no_list l f inj fun n => (List.mem_cons.1 (h n)).resolve_left fun e => some ⟨n, e⟩

/-- A list that contains the numbers below `n` has at least `n` entries. -/
theorem long_list : ∀ (n : Nat) (l : List Nat), (∀ r, r < n → r ∈ l) → n ≤ l.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, l, h => by
    have mem := h n (Nat.lt_succ_self n)
    have ih := long_list n (l.erase n) fun r hr =>
      (List.mem_erase_of_ne (by omega)).2 (h r (by omega))
    rw [List.length_erase_of_mem mem] at ih
    have : 0 < l.length := List.length_pos_of_mem mem
    omega

/-- **Side by side.** A puzzle with infinitely many endless tracks that never meet has no road. The
position `track r n` is the `n`-th one on track `r`. -/
theorem no_road {Z : Puzzle P} (track : Nat → Nat → P)
    (apart : ∀ r n r' n', track r n = track r' n' → r = r' ∧ n = n')
    (go : ∀ r n, Z.move (track r n) (track r (n + 1))) {w : Nat} {here : Nat → List P} :
    ¬ Road Z w here := by
  intro road
  -- At some place of the road the first `w + 1` tracks have all begun.
  have begun : ∀ m, ∃ z, ∀ r, r < m → ∃ y, y ≤ z ∧ track r 0 ∈ here y := by
    intro m
    induction m with
    | zero => exact ⟨0, fun r h => absurd h (Nat.not_lt_zero r)⟩
    | succ m ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨y, hy⟩ := road.all (track m 0)
      refine ⟨max z y, fun r hr => ?_⟩
      by_cases e : r = m
      · exact ⟨y, by omega, e ▸ hy⟩
      · obtain ⟨x, hx, mem⟩ := hz r (by omega)
        exact ⟨x, by omega, mem⟩
  obtain ⟨z, hz⟩ := begun (w + 1)
  -- Every one of them passes this place, because it can't stay before it.
  have passes : ∀ r, r < w + 1 → ∃ n, track r n ∈ here z := by
    intro r hr
    apply Classical.byContradiction
    intro no
    have before : ∀ n, ∃ y, y < z ∧ track r n ∈ here y := by
      intro n
      induction n with
      | zero =>
        obtain ⟨y, hy, mem⟩ := hz r hr
        refine ⟨y, Nat.lt_of_le_of_ne hy fun e => no ⟨0, e ▸ mem⟩, mem⟩
      | succ n ih =>
        obtain ⟨y, hy, mem⟩ := ih
        obtain ⟨x, h, h'⟩ := road.meet _ _ (go r n)
        refine ⟨x, ?_, h'⟩
        apply Classical.byContradiction
        intro late
        exact no ⟨n, road.stretch _ y z x (by omega) (by omega) mem h⟩
    refine no_list ((List.range z).bind here) (track r) (fun m n e => (apart _ _ _ _ e).2)
      fun n => ?_
    obtain ⟨y, hy, mem⟩ := before n
    exact List.mem_bind.2 ⟨y, List.mem_range.2 hy, mem⟩
  open Classical in
  let name : P → Nat := fun p => if h : ∃ r n, p = track r n then choose h else 0
  have names : ∀ r n, name (track r n) = r := by
    intro r n
    have h : ∃ r' n', track r n = track r' n' := ⟨r, n, rfl⟩
    have e : name (track r n) = Classical.choose h := dif_pos h
    obtain ⟨n', e'⟩ := Classical.choose_spec h
    rw [e]
    exact (apart _ _ _ _ e').1.symm
  have long := long_list (w + 1) ((here z).map name) fun r hr => by
    obtain ⟨n, hn⟩ := passes r hr
    exact List.mem_map.2 ⟨_, hn, names r n⟩
  rw [List.length_map] at long
  have := road.few z
  omega

/-- The endless chess board with one corner. A move goes to one of the next squares. -/
def board : Puzzle (Nat × Nat) where
  move p q := (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
    (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1))
  changes p h := by omega

/-- **The endless board has no road.** -/
theorem board_no_road {w : Nat} {here : Nat → List (Nat × Nat)} : ¬ Road board w here :=
  no_road (fun r n => (r, n)) (fun _ _ _ _ e => Prod.mk.inj e) fun _ _ => Or.inl ⟨rfl, Or.inl rfl⟩

/-! ### What has a road -/

/-- **Short moves.** If the positions are 0, 1, 2 and so on and no move changes the number by more
than `d`, then there is a road with `d + 1` positions at each place. -/
theorem short_moves {Z : Puzzle Nat} {d : Nat}
    (short : ∀ p q, Z.move p q → q ≤ p + d ∧ p ≤ q + d) :
    Road Z (d + 1) fun z => (List.range (d + 1)).map fun i => z + i := by
  have mem : ∀ z p, p ∈ (List.range (d + 1)).map (fun i => z + i) ↔ z ≤ p ∧ p ≤ z + d := by
    intro z p
    rw [List.mem_map]
    constructor
    · intro ⟨i, hi, e⟩
      rw [List.mem_range] at hi
      omega
    · intro h
      exact ⟨p - z, List.mem_range.2 (by omega), by omega⟩
  refine ⟨fun z => ?_, fun p => ⟨p, (mem p p).2 (by omega)⟩, fun p a b c ab bc ha hc => ?_,
    fun p q m => ?_⟩
  · rw [List.length_map, List.length_range]
    exact Nat.le_refl _
  · rw [mem] at ha hc ⊢
    omega
  · have := short p q m
    by_cases le : p ≤ q
    · exact ⟨p, (mem p p).2 (by omega), (mem p q).2 (by omega)⟩
    · exact ⟨q, (mem q p).2 (by omega), (mem q q).2 (by omega)⟩

/-- **Same block or next block.** Cut the positions 0, 1, 2 and so on into blocks of `d`. If every
move stays in its block or goes to a neighbouring block, then there is a road with `2 * d`
positions at each place. This covers all puzzles in which the moves are decided by the remainder
after division by `d` and by the question whether the block is the same or the next. -/
theorem block_moves {Z : Puzzle Nat} {d : Nat} (pos : 0 < d)
    (near : ∀ p q, Z.move p q → q / d ≤ p / d + 1 ∧ p / d ≤ q / d + 1) :
    Road Z (2 * d) fun z => (List.range (2 * d)).map fun i => z + i := by
  have e : 2 * d = (2 * d - 1) + 1 := by omega
  have far : ∀ p q, q / d ≤ p / d + 1 → q ≤ p + (2 * d - 1) := by
    intro p q h
    have h1 := Nat.div_add_mod p d
    have h2 := Nat.div_add_mod q d
    have h3 := Nat.mod_lt q pos
    have h4 := Nat.mul_le_mul_left d h
    rw [Nat.mul_add, Nat.mul_one] at h4
    omega
  have road := short_moves (Z := Z) (d := 2 * d - 1) fun p q m =>
    ⟨far p q (near p q m).1, far q p (near p q m).2⟩
  rw [← e] at road
  exact road

/-! ### One machine plays like another -/

/-- Suppose that a machine with the states `S'` is the puzzle `Z`. Each of its states `a` has a
state `calm a` in another machine, and each state `s` there stands for the state `place s` here.
Then the other machine is the puzzle `Z` as well. -/
theorem simulate {S' : Type} {good : S → Prop} {step : S → S → Prop} {read : S → P}
    {good' : S' → Prop} {step' : S' → S' → Prop} {read' : S' → P} {Z : Puzzle P}
    (T : Plays good' step' read' Z) (place : S → S') (calm : S' → S)
    (fair : ∀ a b, step a b → step b a) (keep : ∀ s t, good s → step s t → good t)
    (stands : ∀ s, good s → good' (place s) ∧ read s = read' (place s))
    (steps : ∀ s t, good s → step s t → place t = place s ∨ step' (place s) (place t))
    (calms : ∀ a, good' a → good (calm a) ∧ read (calm a) = read' a)
    (settle : ∀ s, good s → Run step read s 0 (calm (place s)))
    (lift : ∀ a b, good' a → step' a b → good' b ∧ ∃ k, Run step read (calm a) k (calm b) ∧
      (read' a = read' b → k = 0) ∧ (read' a ≠ read' b → k = 1)) :
    Plays good step read Z := by
  have keep' : ∀ a b, good' a → step' a b → good' b := fun a b ha h => (lift a b ha h).1
  have up : ∀ {a b k}, good' a → Run step' read' a k b → Run step read (calm a) k (calm b) := by
    intro a b k ha p
    induction p with
    | stay => exact .stay
    | still p h e ih =>
      obtain ⟨_, k, go, zero, _⟩ := lift _ _ (p.stays keep' ha) h
      rw [zero e.symm] at go
      exact ih.trans go
    | turn p h e ih =>
      obtain ⟨_, k, go, _, one⟩ := lift _ _ (p.stays keep' ha) h
      rw [one fun c => e c.symm] at go
      exact ih.trans go
  refine plays_of keep (fun p => ?_) (fun s t hs h => ?_) (fun s t hs ht e => ?_) fun p q m => ?_
  · obtain ⟨a, ha, e⟩ := T.shows p
    exact ⟨calm a, (calms a ha).1, (calms a ha).2.trans e⟩
  · have ht := keep s t hs h
    rw [(stands s hs).2, (stands t ht).2]
    rcases steps s t hs h with e | h
    · exact Or.inl (congrArg read' e)
    · by_cases e : read' (place t) = read' (place s)
      · exact Or.inl e
      · have r := (T.same 1 _ _ (stands s hs).1 (stands t ht).1).1 (.turn .stay h e)
        cases r with
        | move r m =>
          cases r
          exact Or.inr m
  · have same : read' (place s) = read' (place t) := by
      rw [← (stands s hs).2, ← (stands t ht).2, e]
    have go := (T.same 0 _ _ (stands s hs).1 (stands t ht).1).2 (by rw [same]; exact .stay)
    exact ((settle s hs).trans (up (stands s hs).1 go)).trans ((settle t ht).back fair)
  · obtain ⟨a, ha, ea⟩ := T.shows p
    obtain ⟨b, hb, eb⟩ := T.shows q
    have go := (T.same 1 a b ha hb).2 (by rw [ea, eb]; exact .move .stay m)
    exact ⟨calm a, calm b, (calms a ha).1, (calms b hb).1, (calms a ha).2.trans ea,
      (calms b hb).2.trans eb, up ha go⟩

/-! ### A row of lamps -/

/-- Only finitely many parts are away from stop 0. -/
def Tame (s : I → Nat) : Prop := ∃ l : List I, ∀ i, ¬ i ∈ l → s i = 0

/-- A move keeps a tame state tame. -/
theorem tame_keep {s t : I → Nat} (h : Slide s t) (hs : Tame s) : Tame t := by
  obtain ⟨i, _, rest⟩ := h
  obtain ⟨l, hl⟩ := hs
  refine ⟨i :: l, fun j hj => ?_⟩
  rw [rest j fun e => hj (e ▸ List.mem_cons_self _ _)]
  exact hl j fun m => hj (List.mem_cons_of_mem _ m)

/-- The parts of the row. There is one rail. Each slot `u` that `D` allows has a lamp and a helper,
which are plates with the two stops 0 and 1. A lamp is on at stop 1. -/
inductive Part (D : Nat → Prop)
  | rail
  | lamp (u : Nat) (h : D u)
  | help (u : Nat) (h : D u)

/-- The names of the rules. -/
inductive Name (D : Nat → Prop)
  | stops (i : Part D)
  | pair (u v : Nat) (hu : D u) (hv : D v)
  | three (u v w : Nat) (hu : D u) (hv : D v) (hw : D w)
  | first
  | next (u : Nat) (h : D u)

section row

variable {D R : Nat → Prop} {T : Nat → Nat → Option P} {Z : Puzzle P}

open Classical in
/-- The stop of lamp `u`. A lamp that is not there counts as off. -/
noncomputable def lamp (s : Part D → Nat) (u : Nat) : Nat :=
  if h : D u then s (.lamp u h) else 0

open Classical in
/-- The stop of helper `u`. A helper that is not there counts as off. -/
noncomputable def help (s : Part D → Nat) (u : Nat) : Nat :=
  if h : D u then s (.help u h) else 0

theorem lamp_at (s : Part D → Nat) {u : Nat} (h : D u) : lamp s u = s (.lamp u h) := dif_pos h

theorem help_at (s : Part D → Nat) {u : Nat} (h : D u) : help s u = s (.help u h) := dif_pos h

theorem lamp_off (s : Part D → Nat) {u : Nat} (h : ¬ D u) : lamp s u = 0 := dif_neg h

open Classical in
/-- The parts of slot `u`. -/
noncomputable def slot (D : Nat → Prop) (u : Nat) : List (Part D) :=
  if h : D u then [.lamp u h, .help u h] else []

theorem slot_same {s t : Part D → Nat} {u : Nat} (h : ∀ i, i ∈ slot D u → s i = t i) :
    lamp s u = lamp t u ∧ help s u = help t u := by
  by_cases hu : D u
  · have e : slot D u = [.lamp u hu, .help u hu] := dif_pos hu
    rw [lamp_at s hu, lamp_at t hu, help_at s hu, help_at t hu]
    exact ⟨h _ (by rw [e]; simp), h _ (by rw [e]; simp)⟩
  · have z : ∀ s : Part D → Nat, lamp s u = 0 ∧ help s u = 0 := fun s => ⟨dif_neg hu, dif_neg hu⟩
    rw [(z s).1, (z s).2, (z t).1, (z t).2]
    exact ⟨rfl, rfl⟩

/-- At stop `z` of the rail the slots `u` and `v` hold the same position or two positions joined by
a move. -/
def Fit (T : Nat → Nat → Option P) (Z : Puzzle P) (z u v : Nat) : Prop :=
  ∃ p q, T z u = some p ∧ T z v = some q ∧ (p = q ∨ Z.move p q)

/-- **The row machine.** `T z u` is the position in slot `u` while the rail is at stop `z`, if the
slot is in use. The rail has the stops that `R` allows, and each plate has two stops. Two lamps are
on together only if their slots fit, and a single lamp is on only if its slot is in use. Three
lamps are never on together. Lamp 0 or helper 0 is on. If a helper is on, then the next lamp or the
next helper is on. So a helper says that there is a lamp further on. -/
noncomputable def row (R D : Nat → Prop) (T : Nat → Nat → Option P) (Z : Puzzle P) :
    Machine (Part D) (Name D) where
  parts
    | .stops i => [i]
    | .pair u v hu hv => [.rail, .lamp u hu, .lamp v hv]
    | .three u v w hu hv hw => [.lamp u hu, .lamp v hv, .lamp w hw]
    | .first => slot D 0
    | .next u h => .help u h :: slot D (u + 1)
  ok
    | .stops .rail, s => R (s .rail)
    | .stops (.lamp u h), s => s (.lamp u h) < 2
    | .stops (.help u h), s => s (.help u h) < 2
    | .pair u v hu hv, s => s (.lamp u hu) = 1 → s (.lamp v hv) = 1 → Fit T Z (s .rail) u v
    | .three u v w hu hv hw, s => s (.lamp u hu) = 1 → s (.lamp v hv) = 1 → s (.lamp w hw) = 1 →
        u = v ∨ v = w ∨ u = w
    | .first, s => lamp s 0 = 1 ∨ help s 0 = 1
    | .next u h, s => s (.help u h) = 1 → lamp s (u + 1) = 1 ∨ help s (u + 1) = 1
  only k s t h ok := by
    cases k with
    | stops i =>
      have e := h i (by simp)
      cases i with
      | rail =>
        show R (t .rail)
        exact e ▸ ok
      | lamp u hu => exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) ok
      | help u hu => exact Nat.lt_of_le_of_lt (Nat.le_of_eq e.symm) ok
    | pair u v hu hv =>
      have a := h .rail (by simp)
      have b := h (.lamp u hu) (by simp)
      have c := h (.lamp v hv) (by simp)
      intro x y
      exact a ▸ ok (b.trans x) (c.trans y)
    | three u v w hu hv hw =>
      have a := h (.lamp u hu) (by simp)
      have b := h (.lamp v hv) (by simp)
      have c := h (.lamp w hw) (by simp)
      intro x y z
      exact ok (a.trans x) (b.trans y) (c.trans z)
    | first =>
      obtain ⟨a, b⟩ := slot_same h
      exact ok.imp a.symm.trans b.symm.trans
    | next u hu =>
      obtain ⟨a, b⟩ := slot_same fun i hi => h i (List.mem_cons_of_mem _ hi)
      intro x
      exact (ok ((h _ (List.mem_cons_self _ _)).trans x)).imp a.symm.trans b.symm.trans

/-- No rule of the row looks at more than three parts. -/
theorem row_short (k : Name D) : ((row R D T Z).parts k).length ≤ 3 := by
  have h : ∀ u, (slot D u).length ≤ 2 := by
    intro u
    unfold slot
    split <;> simp
  cases k with
  | stops _ => exact (by decide : 1 ≤ 3)
  | pair _ _ _ _ => exact Nat.le_refl 3
  | three _ _ _ _ _ _ => exact Nat.le_refl 3
  | first => exact Nat.le_succ_of_le (h 0)
  | next u _ => exact Nat.succ_le_succ (h (u + 1))

/-- The legal states of the row in words. -/
structure Lit (R : Nat → Prop) (T : Nat → Nat → Option P) (Z : Puzzle P) (s : Part D → Nat) :
    Prop where
  rail : R (s .rail)
  two : ∀ u, lamp s u < 2 ∧ help s u < 2
  pair : ∀ u v, lamp s u = 1 → lamp s v = 1 → Fit T Z (s .rail) u v
  three : ∀ u v w, lamp s u = 1 → lamp s v = 1 → lamp s w = 1 → u = v ∨ v = w ∨ u = w
  first : lamp s 0 = 1 ∨ help s 0 = 1
  next : ∀ u, help s u = 1 → lamp s (u + 1) = 1 ∨ help s (u + 1) = 1

theorem there {s : Part D → Nat} {u : Nat} : lamp s u = 1 ∨ help s u = 1 → D u := by
  intro h
  apply Classical.byContradiction
  intro hu
  have a : lamp s u = 0 := dif_neg hu
  have b : help s u = 0 := dif_neg hu
  omega

theorem row_legal {s : Part D → Nat} : (row R D T Z).Legal s ↔ Lit R T Z s := by
  constructor
  · intro h
    refine ⟨h (.stops .rail), fun u => ?_, fun u v a b => ?_, fun u v w a b c => ?_, h .first,
      fun u a => ?_⟩
    · by_cases hu : D u
      · rw [lamp_at s hu, help_at s hu]
        exact ⟨h (.stops (.lamp u hu)), h (.stops (.help u hu))⟩
      · have a : lamp s u = 0 := dif_neg hu
        have b : help s u = 0 := dif_neg hu
        omega
    · have hu := there (Or.inl a)
      have hv := there (Or.inl b)
      rw [lamp_at s hu] at a
      rw [lamp_at s hv] at b
      exact h (.pair u v hu hv) a b
    · have hu := there (Or.inl a)
      have hv := there (Or.inl b)
      have hw := there (Or.inl c)
      rw [lamp_at s hu] at a
      rw [lamp_at s hv] at b
      rw [lamp_at s hw] at c
      exact h (.three u v w hu hv hw) a b c
    · have hu := there (Or.inr a)
      rw [help_at s hu] at a
      exact h (.next u hu) a
  · intro h k
    cases k with
    | stops i =>
      cases i with
      | rail => exact h.rail
      | lamp u hu => exact Nat.lt_of_le_of_lt (Nat.le_of_eq (lamp_at s hu).symm) (h.two u).1
      | help u hu => exact Nat.lt_of_le_of_lt (Nat.le_of_eq (help_at s hu).symm) (h.two u).2
    | pair u v hu hv =>
      exact fun a b => h.pair u v ((lamp_at s hu).trans a) ((lamp_at s hv).trans b)
    | three u v w hu hv hw =>
      exact fun a b c => h.three u v w ((lamp_at s hu).trans a) ((lamp_at s hv).trans b)
        ((lamp_at s hw).trans c)
    | first => exact h.first
    | next u hu => exact fun a => h.next u ((help_at s hu).trans a)

/-! ### The first lamp that is on -/

theorem least (p : Nat → Prop) (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, m < n → ¬ p m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases some : ∃ m, m < n ∧ p m
    · obtain ⟨m, hm, pm⟩ := some
      exact ih m hm pm
    · exact ⟨n, hn, fun m hm pm => some ⟨m, hm, pm⟩⟩

open Classical in
/-- The first number at which `x` is 1. -/
noncomputable def lead (x : Nat → Nat) : Nat :=
  if h : ∃ n, x n = 1 then choose (least (fun n => x n = 1) h) else 0

theorem lead_on {x : Nat → Nat} (h : ∃ n, x n = 1) :
    x (lead x) = 1 ∧ ∀ m, m < lead x → x m ≠ 1 := by
  have e : lead x = Classical.choose (least (fun n => x n = 1) h) := dif_pos h
  rw [e]
  exact Classical.choose_spec (least (fun n => x n = 1) h)

theorem lead_eq {x : Nat → Nat} {u : Nat} (on : x u = 1) (off : ∀ m, m < u → x m ≠ 1) :
    lead x = u := by
  obtain ⟨a, b⟩ := lead_on ⟨u, on⟩
  rcases Nat.lt_trichotomy (lead x) u with h | h | h
  · exact absurd a (off _ h)
  · exact h
  · exact absurd on (b _ h)

/-- In a tame state only finitely many helpers are on. -/
theorem tame_help {s : Part D → Nat} (h : Tame s) : ∃ n, ∀ u, n ≤ u → help s u = 0 := by
  obtain ⟨l, hl⟩ := h
  have bound : ∀ l : List (Part D), ∃ n, ∀ u h, Part.help u h ∈ l → u < n := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ h => absurd h (List.not_mem_nil _)⟩
    | cons i l ih =>
      obtain ⟨n, hn⟩ := ih
      cases i with
      | help v hv =>
        refine ⟨max n (v + 1), fun u h m => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · injection e with e
          omega
        · have := hn u h m
          omega
      | _ =>
        refine ⟨n, fun u h m => ?_⟩
        rcases List.mem_cons.1 m with e | m
        · exact absurd e (by simp)
        · exact hn u h m
  obtain ⟨n, hn⟩ := bound l
  refine ⟨n, fun u hu => ?_⟩
  by_cases h : D u
  · rw [help_at s h]
    exact hl _ fun m => absurd (hn u h m) (by omega)
  · exact dif_neg h

section lit

variable {s : Part D → Nat}

/-- No helper is on behind the last lamp. -/
theorem Lit.dark (h : Lit R T Z s) (tame : Tame s) {i : Nat} (off : ∀ j, i < j → lamp s j ≠ 1) :
    help s i = 0 := by
  obtain ⟨n, hn⟩ := tame_help tame
  have := (h.two i).2
  apply Classical.byContradiction
  intro on
  have all : ∀ d, help s (i + d) = 1 := by
    intro d
    induction d with
    | zero => show help s i = 1; omega
    | succ d ih => exact (h.next _ ih).resolve_left (off _ (by omega))
  have a := all n
  have b := hn (i + n) (by omega)
  omega

/-- All helpers before the first lamp are on. -/
theorem Lit.before (h : Lit R T Z s) {u : Nat} (off : ∀ m, m < u → lamp s m ≠ 1) :
    ∀ i, i < u → help s i = 1
  | 0, hi => h.first.resolve_left (off 0 hi)
  | i + 1, hi => (h.next i (Lit.before h off i (by omega))).resolve_left (off _ hi)

/-- In a tame legal state some lamp is on. -/
theorem Lit.some_on (h : Lit R T Z s) (tame : Tame s) : ∃ u, lamp s u = 1 := by
  apply Classical.byContradiction
  intro no
  have off : ∀ u, lamp s u ≠ 1 := fun u e => no ⟨u, e⟩
  have a := h.before (u := 1) (fun m _ => off m) 0 (by omega)
  have b := h.dark tame (i := 0) fun j _ => off j
  omega

end lit

end row

/-! ### The states that are used -/

section play

variable {D R : Nat → Prop} {T : Nat → Nat → Option P} {Z : Puzzle P}

theorem one_if {c : Prop} [Decidable c] (h : (if c then 1 else 0) = 1) : c := by
  by_cases e : c
  · exact e
  · rw [if_neg e] at h
    exact absurd h Nat.zero_ne_one

/-- The rail is at `z`, the lamps are at `x` and the helpers at `h`. -/
def state (z : Nat) (x h : Nat → Nat) : Part D → Nat
  | .rail => z
  | .lamp u _ => x u
  | .help u _ => h u

theorem lamp_state {z : Nat} {x h : Nat → Nat} (hx : ∀ u, x u ≠ 0 → D u) :
    lamp (state z x h : Part D → Nat) = x := by
  funext u
  by_cases hu : D u
  · exact lamp_at _ hu
  · have a : lamp (state z x h : Part D → Nat) u = 0 := dif_neg hu
    have b : x u = 0 := Classical.byContradiction fun e => hu (hx u e)
    rw [a, b]

theorem help_state {z : Nat} {x h : Nat → Nat} (hh : ∀ u, h u ≠ 0 → D u) :
    help (state z x h : Part D → Nat) = h := by
  funext u
  by_cases hu : D u
  · exact help_at _ hu
  · have a : help (state z x h : Part D → Nat) u = 0 := dif_neg hu
    have b : h u = 0 := Classical.byContradiction fun e => hu (hh u e)
    rw [a, b]

theorem state_eq {s : Part D → Nat} {z : Nat} {x h : Nat → Nat} (hz : s .rail = z)
    (hx : ∀ u, lamp s u = x u) (hh : ∀ u, help s u = h u) : s = state z x h := by
  funext i
  cases i with
  | rail => exact hz
  | lamp u hu => exact (lamp_at s hu).symm.trans (hx u)
  | help u hu => exact (help_at s hu).symm.trans (hh u)

/-- The rail and the first `n` slots form a finite list. -/
theorem upto (D : Nat → Prop) : ∀ n, ∃ l : List (Part D), .rail ∈ l ∧
    ∀ u h, u < n → .lamp u h ∈ l ∧ .help u h ∈ l
  | 0 => ⟨[.rail], by simp, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨l, hr, hl⟩ := upto D n
    refine ⟨slot D n ++ l, List.mem_append.2 (Or.inr hr), fun u h hu => ?_⟩
    by_cases e : u = n
    · subst e
      have e' : slot D u = [.lamp u h, .help u h] := dif_pos h
      rw [e']
      exact ⟨by simp, by simp⟩
    · have := hl u h (by omega)
      exact ⟨List.mem_append.2 (Or.inr this.1), List.mem_append.2 (Or.inr this.2)⟩

theorem tame_state {z : Nat} {x h : Nat → Nat} {n : Nat}
    (far : ∀ i, n ≤ i → x i = 0 ∧ h i = 0) : Tame (state z x h : Part D → Nat) := by
  obtain ⟨l, hr, hl⟩ := upto D n
  refine ⟨l, fun i hi => ?_⟩
  cases i with
  | rail => exact absurd hr hi
  | lamp u hu => exact (far u (Nat.le_of_not_lt fun lt => hi (hl u hu lt).1)).1
  | help u hu => exact (far u (Nat.le_of_not_lt fun lt => hi (hl u hu lt).2)).2

/-- At rest only lamp `u` is on, and so are the helpers before it. -/
def calm (z u : Nat) : Part D → Nat :=
  state z (fun i => if i = u then 1 else 0) fun i => if i < u then 1 else 0

/-- On the way the lamps `u` and `v` are on. The helpers from `k` on up to `v` are on as well. -/
def mid (z u v k : Nat) : Part D → Nat :=
  state z (fun i => if i = u ∨ i = v then 1 else 0)
    fun i => if i < u ∨ (k ≤ i ∧ i < v) then 1 else 0

/-- What the contents of the slots have to satisfy. Slots that are in use are there, and when the
rail goes to the next stop, a slot keeps its position or is empty before or after. -/
structure Plan (R D : Nat → Prop) (T : Nat → Nat → Option P) : Prop where
  down : ∀ u, D (u + 1) → D u
  inside : ∀ z u p, T z u = some p → D u
  gap : ∀ z u p q, R z → R (z + 1) → T z u = some p → T (z + 1) u = some q → p = q

/-- Slot `u` is in use while the rail is at stop `z`. -/
def Held (R : Nat → Prop) (T : Nat → Nat → Option P) (a : Nat × Nat) : Prop :=
  R a.1 ∧ ∃ p, T a.1 a.2 = some p

/-- The position in a slot. -/
def held (T : Nat → Nat → Option P) (start : P) (a : Nat × Nat) : P := (T a.1 a.2).getD start

/-- One hop. The rail goes to the next stop and the slot stays, or the rail stays and we change to a
slot that fits. -/
def Hop (R : Nat → Prop) (T : Nat → Nat → Option P) (Z : Puzzle P) (a b : Nat × Nat) : Prop :=
  Held R T a ∧ Held R T b ∧ ((a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨
    (a.1 = b.1 ∧ Fit T Z a.1 a.2 b.2))

/-- The position that the row shows is the one in the slot of the first lamp that is on. -/
noncomputable def rowRead (T : Nat → Nat → Option P) (start : P) (s : Part D → Nat) : P :=
  held T start (s .rail, lead (lamp s))

theorem Plan.low (plan : Plan R D T) {m n : Nat} (le : m ≤ n) (h : D n) : D m := by
  obtain ⟨d, e⟩ := Nat.le.dest le
  subst e
  induction d with
  | zero => exact h
  | succ d ih => exact ih (by omega) (plan.down _ h)

theorem Fit.symm (rev : Z.Reversible) {z u v : Nat} (h : Fit T Z z u v) : Fit T Z z v u := by
  obtain ⟨p, q, a, b, c⟩ := h
  exact ⟨q, p, b, a, c.imp Eq.symm (rev _ _)⟩

theorem Fit.left {z u v : Nat} (h : Fit T Z z u v) : Fit T Z z u u := by
  obtain ⟨p, _, a, _, _⟩ := h
  exact ⟨p, p, a, a, Or.inl rfl⟩

section states

variable (plan : Plan R D T) {z u v k : Nat}

theorem calm_lamp (hu : D u) :
    lamp (calm z u : Part D → Nat) = fun i => if i = u then 1 else 0 := by
  refine lamp_state fun i hi => ?_
  by_cases e : i = u
  · exact e ▸ hu
  · simp [e] at hi

include plan

theorem calm_help (hu : D u) :
    help (calm z u : Part D → Nat) = fun i => if i < u then 1 else 0 := by
  refine help_state fun i hi => ?_
  by_cases e : i < u
  · exact plan.low (Nat.le_of_lt e) hu
  · simp [e] at hi

theorem mid_lamp (uv : u < v) (hv : D v) :
    lamp (mid z u v k : Part D → Nat) = fun i => if i = u ∨ i = v then 1 else 0 := by
  refine lamp_state fun i hi => ?_
  by_cases e : i = u ∨ i = v
  · exact plan.low (by omega) hv
  · simp [e] at hi

theorem mid_help (uv : u < v) (hv : D v) :
    help (mid z u v k : Part D → Nat) =
      fun i => if i < u ∨ (k ≤ i ∧ i < v) then 1 else 0 := by
  refine help_state fun i hi => ?_
  by_cases e : i < u ∨ (k ≤ i ∧ i < v)
  · exact plan.low (by omega) hv
  · simp [e] at hi

theorem calm_good (h : Held R T (z, u)) :
    (row R D T Z).Legal (calm z u) ∧ Tame (calm z u : Part D → Nat) := by
  obtain ⟨hz, p, hp⟩ := h
  have hu := plan.inside z u p hp
  refine ⟨row_legal.2 ?_, tame_state (n := u + 1) fun i hi => ?_⟩
  · constructor
    · exact hz
    · intro i
      rw [calm_lamp hu, calm_help plan hu]
      constructor
      · show (if i = u then 1 else 0) < 2
        split <;> omega
      · show (if i < u then 1 else 0) < 2
        split <;> omega
    · intro i j a b
      rw [calm_lamp hu] at a b
      have a : i = u := one_if a
      have b : j = u := one_if b
      exact ⟨p, p, a ▸ hp, b ▸ hp, Or.inl rfl⟩
    · intro i j l a b _
      rw [calm_lamp hu] at a b
      have a : i = u := one_if a
      have b : j = u := one_if b
      exact Or.inl (a.trans b.symm)
    · rw [calm_lamp hu, calm_help plan hu]
      by_cases e : u = 0
      · exact Or.inl (if_pos e.symm)
      · exact Or.inr (if_pos (by omega))
    · intro i a
      rw [calm_help plan hu] at a
      rw [calm_lamp hu, calm_help plan hu]
      have a : i < u := one_if a
      by_cases e : i + 1 = u
      · exact Or.inl (if_pos e)
      · exact Or.inr (if_pos (by omega))
  · exact ⟨if_neg (by omega), if_neg (by omega)⟩

theorem mid_good (rev : Z.Reversible) (hz : R z) (fit : Fit T Z z u v) (uv : u < v)
    (uk : u ≤ k) (kv : k ≤ v) :
    (row R D T Z).Legal (mid z u v k) ∧ Tame (mid z u v k : Part D → Nat) := by
  have hv : D v := by
    obtain ⟨_, q, _, hq, _⟩ := fit
    exact plan.inside z v q hq
  refine ⟨row_legal.2 ?_, tame_state (n := v + 1) fun i hi => ?_⟩
  · have on : ∀ {i}, lamp (mid z u v k : Part D → Nat) i = 1 → i = u ∨ i = v := by
      intro i a
      rw [mid_lamp plan uv hv] at a
      exact one_if a
    constructor
    · exact hz
    · intro i
      rw [mid_lamp plan uv hv, mid_help plan uv hv]
      constructor
      · show (if i = u ∨ i = v then 1 else 0) < 2
        split <;> omega
      · show (if i < u ∨ (k ≤ i ∧ i < v) then 1 else 0) < 2
        split <;> omega
    · intro i j a b
      show Fit T Z z i j
      rcases on a with a | a <;> rcases on b with b | b <;> rw [a, b]
      · exact fit.left
      · exact fit
      · exact fit.symm rev
      · exact (fit.symm rev).left
    · intro i j l a b c
      have := on a
      have := on b
      have := on c
      omega
    · rw [mid_lamp plan uv hv, mid_help plan uv hv]
      by_cases e : u = 0
      · exact Or.inl (if_pos (Or.inl e.symm))
      · exact Or.inr (if_pos (by omega))
    · intro i a
      rw [mid_help plan uv hv] at a
      rw [mid_lamp plan uv hv, mid_help plan uv hv]
      have a : i < u ∨ (k ≤ i ∧ i < v) := one_if a
      by_cases e : i + 1 = u ∨ i + 1 = v
      · exact Or.inl (if_pos e)
      · exact Or.inr (if_pos (by omega))
  · exact ⟨if_neg (by omega), if_neg (by omega)⟩

omit plan in
theorem calm_read (start : P) (hu : D u) :
    rowRead T start (calm z u : Part D → Nat) = held T start (z, u) := by
  have e : lead (lamp (calm z u : Part D → Nat)) = u := by
    rw [calm_lamp hu]
    exact lead_eq (if_pos rfl) fun m hm => by rw [if_neg (by omega)]; omega
  show held T start (z, lead (lamp (calm z u))) = _
  rw [e]

theorem mid_read (start : P) (uv : u < v) (hv : D v) :
    rowRead T start (mid z u v k : Part D → Nat) = held T start (z, u) := by
  have e : lead (lamp (mid z u v k : Part D → Nat)) = u := by
    rw [mid_lamp plan uv hv]
    exact lead_eq (if_pos (Or.inl rfl)) fun m hm => by rw [if_neg (by omega)]; omega
  show held T start (z, lead (lamp (mid z u v k))) = _
  rw [e]

omit plan in
/-- One lamp goes on behind the first one. -/
theorem calm_mid (uv : u < v) (hv : D v) :
    Slide (calm z u : Part D → Nat) (mid z u v v) := by
  refine ⟨.lamp v hv, Or.inl ?_, fun j hj => ?_⟩
  · show (if v = u ∨ v = v then 1 else 0) = (if v = u then 1 else 0) + 1
    rw [if_pos (Or.inr rfl), if_neg (by omega)]
  · cases j with
    | rail => rfl
    | lamp w hw =>
      have ne : w ≠ v := fun e => hj (by subst e; rfl)
      show (if w = u ∨ w = v then 1 else 0) = if w = u then 1 else 0
      by_cases e : w = u
      · rw [if_pos (Or.inl e), if_pos e]
      · rw [if_neg (by omega), if_neg e]
    | help w hw =>
      show (if w < u ∨ (v ≤ w ∧ w < v) then 1 else 0) = if w < u then 1 else 0
      by_cases e : w < u
      · rw [if_pos (Or.inl e), if_pos e]
      · rw [if_neg (by omega), if_neg e]

/-- One helper goes off. -/
theorem mid_mid (uv : u < v) (hv : D v) (uk : u ≤ k) (kv : k < v) :
    Slide (mid z u v k : Part D → Nat) (mid z u v (k + 1)) := by
  refine ⟨.help k (plan.low (Nat.le_of_lt kv) hv), Or.inr ?_, fun j hj => ?_⟩
  · show (if k < u ∨ (k ≤ k ∧ k < v) then 1 else 0) =
      (if k < u ∨ (k + 1 ≤ k ∧ k < v) then 1 else 0) + 1
    rw [if_pos (by omega), if_neg (by omega)]
  · cases j with
    | rail => rfl
    | lamp w hw => rfl
    | help w hw =>
      have ne : w ≠ k := fun e => hj (by subst e; rfl)
      show (if w < u ∨ (k + 1 ≤ w ∧ w < v) then 1 else 0) =
        if w < u ∨ (k ≤ w ∧ w < v) then 1 else 0
      by_cases e : w < u ∨ (k ≤ w ∧ w < v)
      · rw [if_pos e, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]

/-- The first lamp goes off. -/
theorem mid_calm (uv : u < v) (hv : D v) :
    Slide (mid z u v u : Part D → Nat) (calm z v) := by
  refine ⟨.lamp u (plan.low (Nat.le_of_lt uv) hv), Or.inr ?_, fun j hj => ?_⟩
  · show (if u = u ∨ u = v then 1 else 0) = (if u = v then 1 else 0) + 1
    rw [if_pos (Or.inl rfl), if_neg (by omega)]
  · cases j with
    | rail => rfl
    | lamp w hw =>
      have ne : w ≠ u := fun e => hj (by subst e; rfl)
      show (if w = v then 1 else 0) = if w = u ∨ w = v then 1 else 0
      by_cases e : w = v
      · rw [if_pos e, if_pos (Or.inr e)]
      · rw [if_neg e, if_neg (by omega)]
    | help w hw =>
      show (if w < v then 1 else 0) = if w < u ∨ (u ≤ w ∧ w < v) then 1 else 0
      by_cases e : w < v
      · rw [if_pos e, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]

omit plan in
/-- The rail goes to the next stop. -/
theorem calm_calm : Slide (calm z u : Part D → Nat) (calm (z + 1) u) :=
  ⟨.rail, Or.inl rfl, fun j hj => by cases j <;> first | rfl | exact absurd rfl hj⟩

end states

/-! ### The row machine plays what its slots play -/

/-- **Every tame legal state can be brought to rest by hidden moves.** -/
theorem row_settle (plan : Plan R D T) (rev : Z.Reversible) (start : P) {s : Part D → Nat}
    (ls : (row R D T Z).Legal s) (tame : Tame s) :
    Run (row R D T Z).Step (rowRead T start) s 0 (calm (s .rail) (lead (lamp s))) := by
  have lit := row_legal.1 ls
  obtain ⟨on, first⟩ := lead_on (lit.some_on tame)
  generalize hu : lead (lamp s) = u at on first
  have bound := lit.two
  have early := lit.before first
  by_cases more : ∃ v, v ≠ u ∧ lamp s v = 1
  · obtain ⟨v, ne, von⟩ := more
    have uv : u < v := by
      rcases Nat.lt_trichotomy u v with h | h | h
      · exact h
      · exact absurd h.symm ne
      · exact absurd von (first v h)
    have hv := there (Or.inl von)
    have only : ∀ i, lamp s i = 1 → i = u ∨ i = v := by
      intro i hi
      have := lit.three i u v hi on von
      omega
    have late : ∀ i, v ≤ i → help s i = 0 := fun i hi =>
      lit.dark tame fun j hj e => by have := only j e; omega
    obtain ⟨k, hk, low⟩ := least (fun i => i = v ∨ (u ≤ i ∧ help s i = 1)) ⟨v, Or.inl rfl⟩
    have uk : u ≤ k := by omega
    have kv : k ≤ v := Nat.le_of_not_lt fun lt => low v lt (Or.inl rfl)
    have on_from : ∀ d, k + d < v → help s (k + d) = 1 := by
      intro d
      induction d with
      | zero =>
        intro lt
        exact (hk.resolve_left (by omega)).2
      | succ d ih =>
        intro lt
        refine (lit.next (k + d) (ih (by omega))).resolve_left fun e => ?_
        have := only (k + d + 1) e
        omega
    have e : s = mid (s .rail) u v k := by
      refine state_eq rfl (fun i => ?_) fun i => ?_
      · show lamp s i = if i = u ∨ i = v then 1 else 0
        by_cases h : i = u ∨ i = v
        · rw [if_pos h]
          rcases h with h | h <;> rw [h] <;> assumption
        · rw [if_neg h]
          have := (bound i).1
          have : lamp s i ≠ 1 := fun e => h (only i e)
          omega
      · show help s i = if i < u ∨ (k ≤ i ∧ i < v) then 1 else 0
        by_cases h : i < u ∨ (k ≤ i ∧ i < v)
        · rw [if_pos h]
          rcases h with h | h
          · exact early i h
          · obtain ⟨d, hd⟩ := Nat.le.dest h.1
            rw [← hd]
            exact on_from d (by omega)
        · rw [if_neg h]
          by_cases far : v ≤ i
          · exact late i far
          · have a := low i (by omega)
            have b := (bound i).2
            have : help s i ≠ 1 := fun e => a (Or.inr ⟨by omega, e⟩)
            omega
    have hz : R (s .rail) := lit.rail
    have fit := lit.pair u v on von
    have good : ∀ j, u ≤ j → j ≤ v → (row R D T Z).Legal (mid (s .rail) u v j) :=
      fun j a b => (mid_good plan rev hz fit uv a b).1
    have read : ∀ j, rowRead T start (mid (s .rail) u v j : Part D → Nat) =
        held T start (s .rail, u) := fun j => mid_read plan start uv hv
    have walk : Run (row R D T Z).Step (rowRead T start) (mid (s .rail) u v k) 0
        (mid (s .rail) u v v) :=
      glide step_symm (fun j => mid (s .rail) u v j) (lo := u) (hi := v)
        (fun j a b => ⟨⟨good j a (Nat.le_of_lt b), good _ (by omega) b,
          mid_mid plan uv hv a b⟩, by rw [read, read]⟩) ⟨uk, kv⟩ ⟨Nat.le_of_lt uv, Nat.le_refl v⟩
    have rest := calm_good plan (T := T) (Z := Z) (z := s .rail) (u := u) ⟨hz, by
      obtain ⟨p, _, hp, _⟩ := fit
      exact ⟨p, hp⟩⟩
    have last : Run (row R D T Z).Step (rowRead T start) (mid (s .rail) u v v) 0
        (calm (s .rail) u) :=
      .still .stay ⟨good v (Nat.le_of_lt uv) (Nat.le_refl v), rest.1, slide_symm (calm_mid uv hv)⟩
        (by rw [read, calm_read start (plan.low (Nat.le_of_lt uv) hv)])
    have all := walk.trans last
    rwa [← e] at all
  · have only : ∀ i, lamp s i = 1 → i = u := fun i hi =>
      Classical.byContradiction fun ne => more ⟨i, ne, hi⟩
    have e : s = calm (s .rail) u := by
      refine state_eq rfl (fun i => ?_) fun i => ?_
      · show lamp s i = if i = u then 1 else 0
        by_cases h : i = u
        · rw [if_pos h, h]
          exact on
        · rw [if_neg h]
          have := (bound i).1
          have : lamp s i ≠ 1 := fun e => h (only i e)
          omega
      · show help s i = if i < u then 1 else 0
        by_cases h : i < u
        · rw [if_pos h]
          exact early i h
        · rw [if_neg h]
          exact lit.dark tame fun j hj e => by have := only j e; omega
    rw [← e]
    exact .stay

/-- The lamp can be changed from one slot to a slot behind it that fits. -/
theorem row_cross (plan : Plan R D T) (rev : Z.Reversible) (start : P) {z u v : Nat} (hz : R z)
    (uv : u < v) (fit : Fit T Z z u v) :
    ∃ k, Run (row R D T Z).Step (rowRead T start) (calm z u) k (calm z v) ∧
      (held T start (z, u) = held T start (z, v) → k = 0) ∧
      (held T start (z, u) ≠ held T start (z, v) → k = 1) := by
  obtain ⟨p, q, hp, hq, _⟩ := id fit
  have hv := plan.inside z v q hq
  have hu := plan.inside z u p hp
  have good : ∀ j, u ≤ j → j ≤ v → (row R D T Z).Legal (mid z u v j) :=
    fun j a b => (mid_good plan rev hz fit uv a b).1
  have read : ∀ j, rowRead T start (mid z u v j : Part D → Nat) = held T start (z, u) :=
    fun j => mid_read plan start uv hv
  have cu := (calm_good plan (Z := Z) (z := z) (u := u) ⟨hz, p, hp⟩).1
  have cv := (calm_good plan (Z := Z) (z := z) (u := v) ⟨hz, q, hq⟩).1
  have one : Run (row R D T Z).Step (rowRead T start) (calm z u) 0 (mid z u v v) :=
    .still .stay ⟨cu, good v (Nat.le_of_lt uv) (Nat.le_refl v), calm_mid uv hv⟩
      (by rw [read, calm_read start hu])
  have walk : Run (row R D T Z).Step (rowRead T start) (mid z u v v) 0 (mid z u v u) :=
    glide step_symm (fun j => mid z u v j) (lo := u) (hi := v)
      (fun j a b => ⟨⟨good j a (Nat.le_of_lt b), good _ (by omega) b,
        mid_mid plan uv hv a b⟩, by rw [read, read]⟩)
      ⟨Nat.le_of_lt uv, Nat.le_refl v⟩ ⟨Nat.le_refl u, Nat.le_of_lt uv⟩
  have last : (row R D T Z).Step (mid z u v u) (calm z v) :=
    ⟨good u (Nat.le_refl u) (Nat.le_of_lt uv), cv, mid_calm plan uv hv⟩
  have go := one.trans walk
  by_cases e : held T start (z, u) = held T start (z, v)
  · exact ⟨0, .still go last (by rw [read, calm_read start hv, e]), fun _ => rfl,
      fun ne => absurd e ne⟩
  · exact ⟨1, .turn go last (by rw [read, calm_read start hv]; exact fun h => e h.symm),
      fun h => absurd h e, fun _ => rfl⟩

/-- **The row machine is the puzzle that its slots are.** If hopping from slot to slot is the
puzzle `Z`, then the row machine is the puzzle `Z`. -/
theorem row_plays (plan : Plan R D T) (rev : Z.Reversible) (start : P)
    (slots : Plays (Held R T) (Hop R T Z) (held T start) Z) :
    Plays (fun s => (row R D T Z).Legal s ∧ Tame s) (row R D T Z).Step (rowRead T start) Z := by
  refine simulate slots (fun s => (s .rail, lead (lamp s))) (fun a => calm a.1 a.2) step_symm
    (fun s t hs h => ⟨h.2.1, tame_keep h.2.2 hs.2⟩) (fun s hs => ⟨?_, rfl⟩) (fun s t hs h => ?_)
    (fun a ha => ?_) (fun s hs => row_settle plan rev start hs.1 hs.2) fun a b ha h => ?_
  · have lit := row_legal.1 hs.1
    obtain ⟨on, _⟩ := lead_on (lit.some_on hs.2)
    obtain ⟨p, _, hp, _⟩ := lit.pair _ _ on on
    exact ⟨lit.rail, p, hp⟩
  · have ls := row_legal.1 hs.1
    have lt := row_legal.1 h.2.1
    have tt := tame_keep h.2.2 hs.2
    obtain ⟨on, first⟩ := lead_on (ls.some_on hs.2)
    obtain ⟨on', first'⟩ := lead_on (lt.some_on tt)
    have here : Held R T (s .rail, lead (lamp s)) := by
      obtain ⟨p, _, hp, _⟩ := ls.pair _ _ on on
      exact ⟨ls.rail, p, hp⟩
    have there' : Held R T (t .rail, lead (lamp t)) := by
      obtain ⟨p, _, hp, _⟩ := lt.pair _ _ on' on'
      exact ⟨lt.rail, p, hp⟩
    obtain ⟨_, _, i, move, rest⟩ := h
    cases i with
    | rail =>
      have same : lamp t = lamp s := funext fun u => by
        by_cases hu : D u
        · rw [lamp_at t hu, lamp_at s hu]
          exact rest _ (by simp)
        · exact (lamp_off t hu).trans (lamp_off s hu).symm
      right
      rw [same] at there'
      show Hop R T Z (s .rail, lead (lamp s)) (t .rail, lead (lamp t))
      rw [same]
      exact ⟨here, there', Or.inl ⟨rfl, move⟩⟩
    | help w hw =>
      have same : lamp t = lamp s := funext fun u => by
        by_cases hu : D u
        · rw [lamp_at t hu, lamp_at s hu]
          exact rest _ (by simp)
        · exact (lamp_off t hu).trans (lamp_off s hu).symm
      left
      show (t .rail, lead (lamp t)) = (s .rail, lead (lamp s))
      rw [same, rest .rail (by simp)]
    | lamp w hw =>
      have rail : t .rail = s .rail := rest _ (by simp)
      have same : ∀ u, u ≠ w → lamp t u = lamp s u := fun u ne => by
        by_cases hu : D u
        · rw [lamp_at t hu, lamp_at s hu]
          exact rest _ fun e => ne (by injection e)
        · exact (lamp_off t hu).trans (lamp_off s hu).symm
      by_cases eq : lead (lamp t) = lead (lamp s)
      · left
        show (t .rail, lead (lamp t)) = (s .rail, lead (lamp s))
        rw [eq, rail]
      · right
        refine ⟨here, there', Or.inr ⟨rail.symm, ?_⟩⟩
        show Fit T Z (s .rail) (lead (lamp s)) (lead (lamp t))
        by_cases e : lead (lamp s) = w
        · exact ls.pair _ _ on ((same _ fun e' => eq (e'.trans e.symm)).symm.trans on')
        · exact rail ▸ lt.pair _ _ ((same _ e).trans on) on'
  · obtain ⟨hz, p, hp⟩ := id ha
    exact ⟨calm_good plan ha, calm_read start (plan.inside _ _ p hp)⟩
  · refine ⟨h.2.1, ?_⟩
    obtain ⟨⟨hz, p, hp⟩, ⟨hz', q, hq⟩, h⟩ := h
    obtain ⟨z, u⟩ := a
    obtain ⟨z', v⟩ := b
    have cu := (calm_good plan (Z := Z) (z := z) (u := u) ⟨hz, p, hp⟩).1
    have cv := (calm_good plan (Z := Z) (z := z') (u := v) ⟨hz', q, hq⟩).1
    have ru := calm_read (T := T) (z := z) start (plan.inside z u p hp)
    have rv := calm_read (T := T) (z := z') start (plan.inside z' v q hq)
    have eu : held T start (z, u) = p := by
      show (T z u).getD start = p
      rw [show T z u = some p from hp]
      rfl
    have ev : held T start (z', v) = q := by
      show (T z' v).getD start = q
      rw [show T z' v = some q from hq]
      rfl
    rcases h with ⟨e, move⟩ | ⟨e, fit⟩
    · -- The rail goes to the next stop.
      have e : u = v := e
      subst e
      have pq : p = q := by
        rcases move with m | m
        · have m : z' = z + 1 := m
          subst m
          exact plan.gap z u p q hz hz' hp hq
        · have m : z = z' + 1 := m
          subst m
          exact (plan.gap z' u q p hz' hz hq hp).symm
      refine ⟨0, .still .stay ⟨cu, cv, ?_⟩ (by rw [ru, rv, eu, ev, pq]), fun _ => rfl,
        fun ne => absurd (by rw [eu, ev, pq]) ne⟩
      rcases move with m | m
      · have m : z' = z + 1 := m
        subst m
        exact calm_calm
      · have m : z = z' + 1 := m
        subst m
        exact slide_symm calm_calm
    · -- We change to another slot.
      have e : z = z' := e
      subst e
      rcases Nat.lt_trichotomy u v with lt | lt | lt
      · exact row_cross plan rev start hz lt fit
      · subst lt
        exact ⟨0, .stay, fun _ => rfl, fun ne => absurd rfl ne⟩
      · obtain ⟨k, go, zero, one⟩ := row_cross plan rev start hz lt (fit.symm rev)
        exact ⟨k, go.back step_symm, fun e => zero e.symm, fun e => one fun e' => e e'.symm⟩

end play

/-! ### Hopping from slot to slot -/

section slots

variable {D R : Nat → Prop} {T : Nat → Nat → Option P} {Z : Puzzle P}

theorem held_some {start p : P} {z u : Nat} (h : T z u = some p) : held T start (z, u) = p := by
  show (T z u).getD start = p
  rw [h]
  rfl

theorem hop_symm (rev : Z.Reversible) (a b : Nat × Nat) (h : Hop R T Z a b) : Hop R T Z b a := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with ⟨e, m⟩ | ⟨e, f⟩
  · exact Or.inl ⟨e.symm, m.symm⟩
  · exact Or.inr ⟨e.symm, e ▸ f.symm rev⟩

/-- A hop keeps the position or makes a move. -/
theorem hop_sound (plan : Plan R D T) (start : P) (a b : Nat × Nat) (h : Hop R T Z a b) :
    held T start b = held T start a ∨ Z.move (held T start a) (held T start b) := by
  obtain ⟨⟨ha, p, hp⟩, ⟨hb, q, hq⟩, h⟩ := h
  obtain ⟨z, u⟩ := a
  obtain ⟨z', v⟩ := b
  rw [held_some hp, held_some hq]
  rcases h with ⟨e, m⟩ | ⟨e, p', q', hp', hq', f⟩
  · left
    have e : u = v := e
    subst e
    rcases m with m | m
    · have m : z' = z + 1 := m
      subst m
      exact (plan.gap z u p q ha hb hp hq).symm
    · have m : z = z' + 1 := m
      subst m
      exact plan.gap z' u q p hb ha hq hp
  · have e : z = z' := e
    subst e
    have a : p' = p := Option.some.inj (hp'.symm.trans hp)
    have b : q' = q := Option.some.inj (hq'.symm.trans hq)
    rw [a, b] at f
    exact f.imp Eq.symm id

/-- In a tame legal state a look at finitely many parts tells the position. -/
theorem row_seen (start : P) {s : Part D → Nat} (ls : (row R D T Z).Legal s) (tame : Tame s) :
    (row R D T Z).Seen (rowRead T start) s := by
  obtain ⟨on, first⟩ := lead_on ((row_legal.1 ls).some_on tame)
  obtain ⟨l, hr, hl⟩ := upto D (lead (lamp s) + 1)
  refine ⟨l, fun t _ same => ?_⟩
  have near : ∀ i, i ≤ lead (lamp s) → lamp t i = lamp s i := by
    intro i hi
    by_cases h : D i
    · rw [lamp_at t h, lamp_at s h]
      exact same _ (hl i h (by omega)).1
    · rw [lamp_off t h, lamp_off s h]
  have e : lead (lamp t) = lead (lamp s) :=
    lead_eq ((near _ (Nat.le_refl _)).trans on) fun m hm => by
      rw [near m (Nat.le_of_lt hm)]
      exact first m hm
  show held T start (t .rail, lead (lamp t)) = held T start (s .rail, lead (lamp s))
  rw [e, same _ hr]

end slots

/-! ### Infinitely many plates -/

/-- **Infinitely many plates are enough if only tame states count.** Take any puzzle with finitely
or countably many positions and reversible moves. There is a machine of plates with at most two
stops each, and no rule looks at more than three of them. It is the puzzle as long as we begin in
a tame state, one with only finitely many plates away from stop 0. In every tame legal state a look
at finitely many plates tells the position. If the puzzle has infinitely many positions, then there
is also a lost legal state in which no such look tells the position. No play from a tame state
leads to a lost state. -/
theorem plates_enough {code : P → Nat} (inj : ∀ p q, code p = code q → p = q) (start : P)
    {Z : Puzzle P} (rev : Z.Reversible) :
    ∃ (I K : Type) (M : Machine I K) (read : (I → Nat) → P),
      (∀ k, (M.parts k).length ≤ 3) ∧ (∀ s, M.Legal s → ∀ i, s i < 2) ∧
      Plays (fun s => M.Legal s ∧ Tame s) M.Step read Z ∧
      (∀ s, M.Legal s → Tame s → M.Seen read s) ∧
      (∀ s t k, M.Legal s → Tame s → Run M.Step read s k t → Tame t ∧ M.Seen read t) ∧
      ((∀ ps : List P, ∃ p, ¬ p ∈ ps) → ∃ t, M.Legal t ∧ ¬ M.Seen read t) := by
  let R : Nat → Prop := fun z => z = 0
  let D : Nat → Prop := fun _ => True
  open Classical in
  let T : Nat → Nat → Option P := fun _ u => if h : ∃ p, code p = u then some (choose h) else none
  have T_code : ∀ z p, T z (code p) = some p := by
    intro z p
    have h : ∃ q, code q = code p := ⟨p, rfl⟩
    have e : T z (code p) = some (Classical.choose h) := dif_pos h
    rw [e, inj _ _ (Classical.choose_spec h)]
  have code_T : ∀ z u p, T z u = some p → u = code p := by
    intro z u p e
    by_cases h : ∃ q, code q = u
    · have e' : T z u = some (Classical.choose h) := dif_pos h
      rw [← Option.some.inj (e'.symm.trans e)]
      exact (Classical.choose_spec h).symm
    · have e' : T z u = none := dif_neg h
      rw [e'] at e
      exact absurd e (by simp)
  have plan : Plan R D T := ⟨fun _ _ => trivial, fun _ _ _ _ => trivial, fun z u p q _ b _ _ =>
    absurd b (Nat.succ_ne_zero z)⟩
  have slots : Plays (Held R T) (Hop R T Z) (held T start) Z := by
    refine plays_of (fun _ _ _ h => h.2.1) (fun p => ⟨(0, code p), ⟨rfl, p, T_code 0 p⟩,
      held_some (T_code 0 p)⟩) (fun a b _ h => hop_sound plan start a b h) ?_ fun p q m => ?_
    · intro ⟨z, u⟩ ⟨z', v⟩ ⟨ha, p, hp⟩ ⟨hb, q, hq⟩ e
      rw [held_some hp, held_some hq] at e
      have eu := code_T z u p hp
      have ev := code_T z' v q hq
      have ez : z = z' := (show z = 0 from ha).trans (show z' = 0 from hb).symm
      rw [eu, ev, e, ez]
      exact .stay
    · refine ⟨(0, code p), (0, code q), ⟨rfl, p, T_code 0 p⟩, ⟨rfl, q, T_code 0 q⟩,
        held_some (T_code 0 p), held_some (T_code 0 q), .turn .stay ⟨⟨rfl, p, T_code 0 p⟩,
        ⟨rfl, q, T_code 0 q⟩, Or.inr ⟨rfl, p, q, T_code 0 p, T_code 0 q, Or.inr m⟩⟩ ?_⟩
      rw [held_some (T_code 0 p), held_some (T_code 0 q)]
      exact fun e => Z.changes p (by rw [e] at m; exact m)
  have two : ∀ s, (row R D T Z).Legal s → ∀ i, s i < 2 := by
    intro s ls i
    cases i with
    | rail =>
      have h : s .rail = 0 := ls (.stops .rail)
      omega
    | lamp u hu => exact ls (.stops (.lamp u hu))
    | help u hu => exact ls (.stops (.help u hu))
  have plays := row_plays plan rev start slots
  refine ⟨_, _, row R D T Z, rowRead T start, row_short, two, plays,
    fun s => row_seen start, fun s t k ls ts p => ?_, fun many => ?_⟩
  · have h := p.stays (good := fun s => (row R D T Z).Legal s ∧ Tame s)
      (fun s t hs h => ⟨h.2.1, tame_keep h.2.2 hs.2⟩) ⟨ls, ts⟩
    exact ⟨h.2, row_seen start h.1 h.2⟩
  · apply Classical.byContradiction
    intro no
    obtain ⟨_, _, ps, _, h⟩ := finitely_many (stops := fun _ => 2) two fun s ls =>
      Classical.byContradiction fun bad => no ⟨s, ls, bad⟩
    obtain ⟨p, hp⟩ := many ps
    obtain ⟨s, hs, e⟩ := plays.shows p
    exact hp (e ▸ h s hs.1)

/-! ### One endless part is enough for a road -/

section lanes

variable {here : Nat → List P}

/-- How the slots are used. The place `j` of the road belongs to the stops `2 * j - 1`, `2 * j` and
`2 * j + 1` of the rail. Meanwhile entry `i` of its list is in slot `2 * i` or `2 * i + 1`. Places
with even `j` use the even slots and places with odd `j` use the odd ones. -/
def lane (here : Nat → List P) (z u : Nat) : Option P :=
  if u % 2 = z / 2 % 2 then (here (z / 2))[u / 2]?
  else if z % 2 = 1 then (here (z / 2 + 1))[u / 2]? else none

theorem lane_at {z j i : Nat} (h : z = 2 * j ∨ z = 2 * j + 1 ∨ z + 1 = 2 * j) :
    lane here z (2 * i + j % 2) = (here j)[i]? := by
  unfold lane
  have e : (2 * i + j % 2) / 2 = i := by omega
  rw [e]
  rcases h with h | h | h
  · have a : z / 2 = j := by omega
    rw [a, if_pos (by omega)]
  · have a : z / 2 = j := by omega
    rw [a, if_pos (by omega)]
  · have a : z / 2 + 1 = j := by omega
    rw [if_neg (by omega), if_pos (by omega), a]

theorem lane_from {z u : Nat} {p : P} (h : lane here z u = some p) :
    ∃ j i, u = 2 * i + j % 2 ∧ (z = 2 * j ∨ z = 2 * j + 1 ∨ z + 1 = 2 * j) ∧
      (here j)[i]? = some p := by
  unfold lane at h
  by_cases a : u % 2 = z / 2 % 2
  · rw [if_pos a] at h
    exact ⟨z / 2, u / 2, by omega, by omega, h⟩
  · rw [if_neg a] at h
    by_cases b : z % 2 = 1
    · rw [if_pos b] at h
      exact ⟨z / 2 + 1, u / 2, by omega, by omega, h⟩
    · rw [if_neg b] at h
      exact absurd h (by simp)

variable {Z : Puzzle P} {w : Nat}

theorem lane_plan (road : Road Z w here) :
    Plan (fun _ => True) (fun u => u < 2 * w) (lane here) := by
  refine ⟨fun u h => by omega, fun z u p h => ?_, fun z u p q _ _ hp hq => ?_⟩
  · obtain ⟨j, i, e, _, hi⟩ := lane_from h
    have lt : i < (here j).length := by
      apply Classical.byContradiction
      intro ge
      rw [List.getElem?_eq_none (by omega)] at hi
      exact absurd hi (by simp)
    have := road.few j
    show u < 2 * w
    omega
  · obtain ⟨j, i, e, c, hi⟩ := lane_from hp
    obtain ⟨j', i', e', c', hi'⟩ := lane_from hq
    have a : j' = j := by omega
    have b : i' = i := by omega
    rw [a, b] at hi'
    exact Option.some.inj (hi.symm.trans hi')

/-- **Hopping along the lanes is the puzzle.** -/
theorem lane_plays (road : Road Z w here) (rev : Z.Reversible) (start : P) :
    Plays (Held (fun _ => True) (lane here)) (Hop (fun _ => True) (lane here) Z)
      (held (lane here) start) Z := by
  have plan := lane_plan road
  have get : ∀ {p j}, p ∈ here j → ∃ i, (here j)[i]? = some p := fun h =>
    List.mem_iff_getElem?.1 h
  have rest : ∀ {j i p}, (here j)[i]? = some p → lane here (2 * j) (2 * i + j % 2) = some p :=
    fun h => (lane_at (Or.inl rfl)).trans h
  -- All places that show one position are joined.
  have quiet : ∀ {a b : Nat × Nat} {p}, lane here a.1 a.2 = some p → lane here b.1 b.2 = some p →
      ((a.2 = b.2 ∧ (b.1 = a.1 + 1 ∨ a.1 = b.1 + 1)) ∨ a.1 = b.1) →
      Run (Hop (fun _ => True) (lane here) Z) (held (lane here) start) a 0 b := by
    intro a b p ha hb h
    refine .still .stay ⟨⟨trivial, p, ha⟩, ⟨trivial, p, hb⟩, h.imp id fun e =>
      ⟨e, p, p, ha, e ▸ hb, Or.inl rfl⟩⟩ ?_
    exact (held_some (u := b.2) hb).trans (held_some (u := a.2) ha).symm
  have along : ∀ {p} d {j i i'}, (here j)[i]? = some p → (here (j + d))[i']? = some p →
      Run (Hop (fun _ => True) (lane here) Z) (held (lane here) start) (2 * j, 2 * i + j % 2) 0
        (2 * (j + d), 2 * i' + (j + d) % 2) := by
    intro p d
    induction d with
    | zero => exact fun h h' => quiet (rest h) (rest h') (Or.inr rfl)
    | succ d ih =>
      intro j i i' h h'
      have between := road.stretch p j (j + d) (j + (d + 1)) (by omega) (by omega)
        (List.mem_iff_getElem?.2 ⟨i, h⟩) (List.mem_iff_getElem?.2 ⟨i', h'⟩)
      obtain ⟨k, hk⟩ := get between
      have one := quiet (a := (2 * (j + d), 2 * k + (j + d) % 2))
        (b := (2 * (j + d) + 1, 2 * k + (j + d) % 2)) (rest hk)
        ((lane_at (Or.inr (Or.inl rfl))).trans hk) (Or.inl ⟨rfl, Or.inl rfl⟩)
      have two := quiet (a := (2 * (j + d) + 1, 2 * k + (j + d) % 2))
        (b := (2 * (j + d) + 1, 2 * i' + (j + (d + 1)) % 2))
        ((lane_at (Or.inr (Or.inl rfl))).trans hk)
        ((lane_at (Or.inr (Or.inr (by omega)))).trans h') (Or.inr rfl)
      have three := quiet (a := (2 * (j + d) + 1, 2 * i' + (j + (d + 1)) % 2))
        (b := (2 * (j + (d + 1)), 2 * i' + (j + (d + 1)) % 2))
        ((lane_at (Or.inr (Or.inr (by omega)))).trans h') (rest h')
        (Or.inl ⟨rfl, Or.inl (by show 2 * (j + (d + 1)) = 2 * (j + d) + 1 + 1; omega)⟩)
      exact (((ih h hk).trans one).trans two).trans three
  have calm : ∀ {z u p}, lane here z u = some p → ∃ j i, (here j)[i]? = some p ∧
      Run (Hop (fun _ => True) (lane here) Z) (held (lane here) start) (z, u) 0
        (2 * j, 2 * i + j % 2) := by
    intro z u p h
    obtain ⟨j, i, e, c, hi⟩ := lane_from h
    refine ⟨j, i, hi, quiet h (rest hi) ?_⟩
    show (u = 2 * i + j % 2 ∧ (2 * j = z + 1 ∨ z = 2 * j + 1)) ∨ z = 2 * j
    omega
  refine plays_of (fun _ _ _ h => h.2.1) (fun p => ?_) (fun a b _ h => hop_sound plan start a b h)
    ?_ fun p q m => ?_
  · obtain ⟨j, hj⟩ := road.all p
    obtain ⟨i, hi⟩ := get hj
    exact ⟨(2 * j, 2 * i + j % 2), ⟨trivial, p, rest hi⟩, held_some (rest hi)⟩
  · intro ⟨z, u⟩ ⟨z', v⟩ ⟨_, p, hp⟩ ⟨_, q, hq⟩ e
    rw [held_some hp, held_some hq] at e
    subst e
    obtain ⟨j, i, hi, go⟩ := calm hp
    obtain ⟨j', i', hi', go'⟩ := calm hq
    have link : Run (Hop (fun _ => True) (lane here) Z) (held (lane here) start)
        (2 * j, 2 * i + j % 2) 0 (2 * j', 2 * i' + j' % 2) := by
      rcases Nat.le_total j j' with le | le
      · obtain ⟨d, e⟩ := Nat.le.dest le
        subst e
        exact along d hi hi'
      · obtain ⟨d, e⟩ := Nat.le.dest le
        subst e
        exact (along d hi' hi).back (hop_symm rev)
    exact (go.trans link).trans (go'.back (hop_symm rev))
  · obtain ⟨j, hp, hq⟩ := road.meet p q m
    obtain ⟨i, hi⟩ := get hp
    obtain ⟨i', hi'⟩ := get hq
    refine ⟨(2 * j, 2 * i + j % 2), (2 * j, 2 * i' + j % 2), ⟨trivial, p, rest hi⟩,
      ⟨trivial, q, rest hi'⟩, held_some (rest hi), held_some (rest hi'),
      .turn .stay ⟨⟨trivial, p, rest hi⟩, ⟨trivial, q, rest hi'⟩,
        Or.inr ⟨rfl, p, q, rest hi, rest hi', Or.inr m⟩⟩ ?_⟩
    rw [held_some (rest hi), held_some (rest hi')]
    exact fun e => Z.changes p (by rw [e] at m; exact m)

end lanes

/-! ### Finite, endless and countable -/

/-- There is a finite list of everything of this kind. -/
def Finite (α : Type) : Prop := ∃ l : List α, ∀ a, a ∈ l

theorem Finite.onto {α β : Type} (h : Finite α) (f : α → β) (onto : ∀ b, ∃ a, f a = b) :
    Finite β := by
  obtain ⟨l, hl⟩ := h
  refine ⟨l.map f, fun b => ?_⟩
  obtain ⟨a, e⟩ := onto b
  exact List.mem_map.2 ⟨a, hl a, e⟩

theorem Finite.pair {α β : Type} (h : Finite α) (h' : Finite β) : Finite (α × β) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨l.bind fun a => m.map fun b => (a, b), fun ⟨a, b⟩ => ?_⟩
  exact List.mem_bind.2 ⟨a, hl a, List.mem_map.2 ⟨b, hm b, rfl⟩⟩

theorem Finite.either {α β : Type} (h : Finite α) (h' : Finite β) : Finite (α ⊕ β) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨m, hm⟩ := h'
  refine ⟨l.map Sum.inl ++ m.map Sum.inr, fun a => List.mem_append.2 ?_⟩
  cases a with
  | inl a => exact Or.inl (List.mem_map.2 ⟨a, hl a, rfl⟩)
  | inr b => exact Or.inr (List.mem_map.2 ⟨b, hm b, rfl⟩)

theorem finite_below : ∀ n : Nat, Finite {u : Nat // u < n}
  | 0 => ⟨[], fun u => absurd u.2 (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨l, hl⟩ := finite_below n
    refine ⟨⟨n, Nat.lt_succ_self n⟩ :: l.map fun u => ⟨u.1, by have := u.2; omega⟩, fun u => ?_⟩
    by_cases e : u.1 = n
    · exact List.mem_cons.2 (Or.inl (Subtype.ext e))
    · refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨⟨u.1, ?_⟩, hl _, rfl⟩))
      have := u.2
      omega

/-- The plates of a row with `n` slots. There are `2 * n` of them. -/
theorem row_parts : ∀ n : Nat, ∃ l : List (Part fun u => u < n), l.length = 2 * n ∧
    ∀ i, i ∈ l ↔ i ≠ .rail
  | 0 => by
    refine ⟨[], rfl, fun i => ⟨fun h => absurd h (List.not_mem_nil i), fun ne => ?_⟩⟩
    cases i with
    | rail => exact absurd rfl ne
    | lamp u h => exact absurd h (Nat.not_lt_zero u)
    | help u h => exact absurd h (Nat.not_lt_zero u)
  | n + 1 => by
    obtain ⟨l, size, hl⟩ := row_parts n
    let up : Part (fun u => u < n) → Part fun u => u < n + 1 := fun i =>
      match i with
      | .rail => .rail
      | .lamp u h => .lamp u (Nat.lt_succ_of_lt h)
      | .help u h => .help u (Nat.lt_succ_of_lt h)
    refine ⟨.lamp n (Nat.lt_succ_self n) :: .help n (Nat.lt_succ_self n) :: l.map up, ?_,
      fun i => ⟨fun h => ?_, fun ne => ?_⟩⟩
    · rw [List.length_cons, List.length_cons, List.length_map, size]
      omega
    · rcases List.mem_cons.1 h with e | h
      · rw [e]
        simp
      · rcases List.mem_cons.1 h with e | h
        · rw [e]
          simp
        · obtain ⟨j, hj, e⟩ := List.mem_map.1 h
          cases j with
          | rail => exact absurd rfl ((hl _).1 hj)
          | lamp u hu =>
            rw [← e]
            simp [up]
          | help u hu =>
            rw [← e]
            simp [up]
    · cases i with
      | rail => exact absurd rfl ne
      | lamp u h =>
        by_cases e : u = n
        · subst e
          exact List.mem_cons_self _ _
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
            ⟨.lamp u (by omega), (hl _).2 (by simp), rfl⟩))
      | help u h =>
        by_cases e : u = n
        · subst e
          exact List.mem_cons_of_mem _ (List.mem_cons_self _ _)
        · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2
            ⟨.help u (by omega), (hl _).2 (by simp), rfl⟩))

/-- A row with finitely many slots has finitely many rules. -/
theorem row_rules (n : Nat) : Finite (Name fun u => u < n) := by
  have slots := finite_below n
  have parts : Finite (Part fun u => u < n) := by
    obtain ⟨l, _, hl⟩ := row_parts n
    refine ⟨.rail :: l, fun i => ?_⟩
    by_cases e : i = .rail
    · exact e ▸ List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ ((hl i).2 e)
  have one : Finite Unit := ⟨[()], fun _ => List.mem_cons_self _ _⟩
  refine (((parts.either (slots.pair slots)).either (slots.pair (slots.pair slots))).either
    (one.either slots)).onto (fun x => match x with
      | .inl (.inl (.inl i)) => .stops i
      | .inl (.inl (.inr (u, v))) => .pair u.1 v.1 u.2 v.2
      | .inl (.inr (u, v, w)) => .three u.1 v.1 w.1 u.2 v.2 w.2
      | .inr (.inl _) => .first
      | .inr (.inr u) => .next u.1 u.2) fun k => ?_
  cases k with
  | stops i => exact ⟨.inl (.inl (.inl i)), rfl⟩
  | pair u v hu hv => exact ⟨.inl (.inl (.inr (⟨u, hu⟩, ⟨v, hv⟩))), rfl⟩
  | three u v w hu hv hw => exact ⟨.inl (.inr (⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩)), rfl⟩
  | first => exact ⟨.inr (.inl ()), rfl⟩
  | next u hu => exact ⟨.inr (.inr ⟨u, hu⟩), rfl⟩

/-- **One endless part is enough for a road.** Suppose that the moves of a puzzle are reversible
and that its positions lie along an endless road with at most `w` of them at each place. Then there
is a machine with one endless slider and `4 * w` plates with two stops each that is this puzzle. It
has finitely many rules, and no rule looks at more than three parts. -/
theorem road_enough {Z : Puzzle P} {w : Nat} {here : Nat → List P} (road : Road Z w here)
    (rev : Z.Reversible) (start : P) :
    ∃ (I K : Type) (M : Machine I K) (read : (I → Nat) → P) (rail : I) (plates : List I),
      plates.length = 4 * w ∧ (∀ i, i ∈ plates ↔ i ≠ rail) ∧
      (∀ s, M.Legal s → ∀ i, i ∈ plates → s i < 2) ∧
      Finite K ∧ (∀ k, (M.parts k).length ≤ 3) ∧ Plays M.Legal M.Step read Z := by
  obtain ⟨plates, size, all⟩ := row_parts (2 * w)
  have tame : (fun s => (row (fun _ => True) (fun u => u < 2 * w) (lane here) Z).Legal s ∧ Tame s) =
      (row (fun _ => True) (fun u => u < 2 * w) (lane here) Z).Legal := by
    funext s
    refine propext ⟨And.left, fun h => ⟨h, .rail :: plates, fun i hi => ?_⟩⟩
    have ne : i ≠ .rail := fun e => hi (e ▸ List.mem_cons_self _ _)
    exact absurd (List.mem_cons_of_mem _ ((all i).2 ne)) hi
  have plays := row_plays (lane_plan road) rev start (lane_plays road rev start)
  rw [tame] at plays
  refine ⟨_, _, _, _, .rail, plates, by omega, all, fun s ls i hi => ?_, row_rules _, row_short,
    plays⟩
  cases i with
  | rail => exact absurd rfl ((all _).1 hi)
  | lamp u hu => exact ls (.stops (.lamp u hu))
  | help u hu => exact ls (.stops (.help u hu))

/-- **Two endless parts are enough for every puzzle.** Take any puzzle with finitely or countably
many positions and reversible moves. Two endless sliders and a pin with four stops are this puzzle.
There is a single rule, and it looks at these three parts. -/
theorem two_endless_enough {spot : P → Nat} (inj : ∀ p q, spot p = spot q → p = q) (start : P)
    {Z : Puzzle P} (rev : Z.Reversible) :
    ∃ (M : Machine Three Unit) (read : (Three → Nat) → P),
      M.parts () = [.first, .second, .pin] ∧ (∀ s, M.Legal s → s .pin < 4) ∧
      Plays M.Legal M.Step read Z := by
  refine ⟨drilled (fun _ => True) spot Z, _, rfl, fun s ls => ?_,
    drilled_plays (fun _ h => h) inj (fun _ => trivial) start rev⟩
  rcases (ls ()).2 with h | h | h <;> omega

/-- **Three parts for a finite puzzle.** Take any puzzle with at most `N` positions and reversible
moves. Two sliders with `2 * N` stops each and a pin with four stops are this puzzle. There is a
single rule, and it looks at these three parts. -/
theorem three_parts_enough {spot : P → Nat} (inj : ∀ p q, spot p = spot q → p = q) {N : Nat}
    (few : ∀ p, spot p < N) (start : P) {Z : Puzzle P} (rev : Z.Reversible) :
    ∃ (M : Machine Three Unit) (read : (Three → Nat) → P),
      M.parts () = [.first, .second, .pin] ∧
      (∀ s, M.Legal s → s .first < 2 * N ∧ s .second < 2 * N ∧ s .pin < 4) ∧
      Plays M.Legal M.Step read Z := by
  refine ⟨drilled (fun n => n < 2 * N) spot Z, _, rfl, fun s ls => ?_,
    drilled_plays (fun _ h => by omega) inj (fun p => by have := few p; omega) start rev⟩
  obtain ⟨⟨a, b⟩, h⟩ := ls ()
  refine ⟨a, b, ?_⟩
  rcases h with h | h | h <;> omega

/-! ### How many endless parts a puzzle needs -/

/-- **The puzzle can be made with at most `e` endless parts.** There is a machine with finitely many
parts and finitely many rules, no rule looks at more than three parts, all parts except at most `e`
have finitely many stops, and the machine is the puzzle. -/
def Made (e : Nat) (Z : Puzzle P) : Prop :=
  ∃ (I K : Type) (M : Machine I K) (read : (I → Nat) → P) (endless others : List I)
    (stops : I → Nat), Finite K ∧ (∀ k, (M.parts k).length ≤ 3) ∧ endless.length ≤ e ∧
    (∀ i, i ∈ endless ∨ i ∈ others) ∧ (∀ s, M.Legal s → ∀ i, i ∈ others → s i < stops i) ∧
    Plays M.Legal M.Step read Z

theorem Made.reversible {e : Nat} {Z : Puzzle P} (h : Made e Z) : Z.Reversible := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, plays⟩ := h
  exact reversible_of_plays step_symm plays

theorem Made.more {e e' : Nat} {Z : Puzzle P} (le : e ≤ e') (h : Made e Z) : Made e' Z := by
  obtain ⟨I, K, M, read, endless, others, stops, a, b, c, d⟩ := h
  exact ⟨I, K, M, read, endless, others, stops, a, b, Nat.le_trans c le, d⟩

/-- The positions of a finite list are numbered by their places in the list. -/
theorem numbered (h : Finite P) :
    ∃ (spot : P → Nat) (N : Nat), (∀ p q, spot p = spot q → p = q) ∧ ∀ p, spot p < N := by
  obtain ⟨l, hl⟩ := h
  have find : ∀ p, ∃ i, l[i]? = some p := fun p => List.mem_iff_getElem?.1 (hl p)
  refine ⟨fun p => Classical.choose (find p), l.length, fun p q e => ?_, fun p => ?_⟩
  · have a := Classical.choose_spec (find p)
    have b := Classical.choose_spec (find q)
    have e : Classical.choose (find p) = Classical.choose (find q) := e
    rw [e] at a
    exact Option.some.inj (a.symm.trans b)
  · have a := Classical.choose_spec (find p)
    apply Classical.byContradiction
    intro ge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt ge)] at a
    exact absurd a (by simp)

/-- **No endless part.** A puzzle can be made without an endless part exactly if its moves are
reversible and it has only finitely many positions. -/
theorem made_zero (start : P) (Z : Puzzle P) : Made 0 Z ↔ Z.Reversible ∧ Finite P := by
  constructor
  · intro h
    refine ⟨h.reversible, ?_⟩
    obtain ⟨I, K, M, read, endless, others, stops, _, _, none, all, ends, plays⟩ := h
    obtain ⟨ps, _, hps⟩ := few_shown (read := read) others M.Legal ends fun s t _ _ same =>
      congrArg read (funext fun i => same i ((all i).resolve_left fun h => by
        rw [List.length_eq_zero.1 (Nat.le_zero.1 none)] at h
        exact List.not_mem_nil i h))
    exact ⟨ps, fun p => (hps p).2 (plays.shows p)⟩
  · intro ⟨rev, fin⟩
    obtain ⟨spot, N, inj, few⟩ := numbered fin
    obtain ⟨M, read, parts, ends, plays⟩ := three_parts_enough inj few start rev
    refine ⟨Three, Unit, M, read, [], [.first, .second, .pin], fun i => 2 * N + 4,
      ⟨[()], fun _ => List.mem_cons_self _ _⟩, fun k => ?_, Nat.le_refl 0,
      fun i => Or.inr (by cases i <;> simp), fun s ls i _ => ?_, plays⟩
    · cases k
      rw [parts]
      exact Nat.le_refl 3
    · have := ends s ls
      show s i < 2 * N + 4
      cases i <;> omega

/-- **One endless part.** A puzzle can be made with at most one endless part exactly if its moves
are reversible and its positions lie along an endless road on which the number of positions at one
place is bounded. -/
theorem made_one (start : P) (Z : Puzzle P) :
    Made 1 Z ↔ Z.Reversible ∧ ∃ w here, Road Z w here := by
  constructor
  · intro h
    refine ⟨h.reversible, ?_⟩
    obtain ⟨I, K, M, read, endless, others, stops, _, _, one, all, ends, plays⟩ := id h
    cases endless with
    | nil =>
      have h0 : Made 0 Z := ⟨I, K, M, read, [], others, stops, by assumption, by assumption,
        Nat.le_refl 0, all, ends, plays⟩
      obtain ⟨l, hl⟩ := ((made_zero start Z).1 h0).2
      exact ⟨l.length, fun _ => l, fun _ => Nat.le_refl _, fun p => ⟨0, hl p⟩,
        fun p _ _ _ _ _ _ _ => hl p, fun p q _ => ⟨0, hl p, hl q⟩⟩
    | cons rail rest =>
      have nil : rest = [] := List.length_eq_zero.1 (by
        rw [List.length_cons] at one
        omega)
      subst nil
      obtain ⟨here, road⟩ := road_needed (rail := rail) (fun i ne => (all i).resolve_left fun h =>
        ne (List.mem_singleton.1 h)) ends plays
      exact ⟨_, here, road⟩
  · intro ⟨rev, w, here, road⟩
    obtain ⟨I, K, M, read, rail, plates, _, all, ends, fin, short, plays⟩ :=
      road_enough road rev start
    refine ⟨I, K, M, read, [rail], plates, fun _ => 2, fin, short, Nat.le_refl 1, fun i => ?_,
      ends, plays⟩
    by_cases e : i = rail
    · exact Or.inl (List.mem_singleton.2 e)
    · exact Or.inr ((all i).2 e)

/-- A number for every finite list of numbers. -/
def packed : List Nat → Nat
  | [] => 0
  | a :: l => 2 ^ a * (2 * packed l + 1)

theorem packed_inj : ∀ l m : List Nat, packed l = packed m → l = m := by
  have odd : ∀ a b x y : Nat, 2 ^ a * (2 * x + 1) = 2 ^ b * (2 * y + 1) → a = b ∧ x = y := by
    intro a
    induction a with
    | zero =>
      intro b x y e
      cases b with
      | zero => exact ⟨rfl, by omega⟩
      | succ b =>
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc] at e
        omega
    | succ a ih =>
      intro b x y e
      cases b with
      | zero =>
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc] at e
        omega
      | succ b =>
        rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_comm (2 ^ b) 2,
          Nat.mul_assoc, Nat.mul_assoc] at e
        obtain ⟨h, h'⟩ := ih b x y (by omega)
        exact ⟨by omega, h'⟩
  have pos : ∀ a x : Nat, 0 < 2 ^ a * (2 * x + 1) := fun a x =>
    Nat.mul_pos (Nat.pos_pow_of_pos a (by omega)) (by omega)
  intro l
  induction l with
  | nil =>
    intro m e
    cases m with
    | nil => rfl
    | cons b m => exact absurd e.symm (Nat.ne_of_gt (pos b (packed m)))
  | cons a l ih =>
    intro m e
    cases m with
    | nil => exact absurd e (Nat.ne_of_gt (pos a (packed l)))
    | cons b m =>
      obtain ⟨h, h'⟩ := odd a b _ _ e
      rw [h, ih m h']

/-- The positions can be numbered, perhaps with infinitely many numbers. -/
def Countable (α : Type) : Prop := ∃ spot : α → Nat, ∀ p q, spot p = spot q → p = q

/-- **Two or more endless parts.** For every `e` from 2 on, a puzzle can be made with at most `e`
endless parts exactly if its moves are reversible and its positions can be numbered. So a third
endless part adds nothing. -/
theorem made_two (start : P) (Z : Puzzle P) {e : Nat} (two : 2 ≤ e) :
    Made e Z ↔ Z.Reversible ∧ Countable P := by
  constructor
  · intro h
    refine ⟨h.reversible, ?_⟩
    obtain ⟨I, K, M, read, endless, others, stops, _, _, _, all, _, plays⟩ := h
    refine ⟨fun p => packed ((endless ++ others).map (Classical.choose (plays.shows p))),
      fun p q e => ?_⟩
    have same := packed_inj _ _ e
    have eq : Classical.choose (plays.shows p) = Classical.choose (plays.shows q) := by
      funext i
      exact List.map_inj_left.1 same i (List.mem_append.2 (all i))
    rw [← (Classical.choose_spec (plays.shows p)).2, ← (Classical.choose_spec (plays.shows q)).2,
      eq]
  · intro ⟨rev, spot, inj⟩
    obtain ⟨M, read, parts, ends, plays⟩ := two_endless_enough inj start rev
    refine ⟨Three, Unit, M, read, [.first, .second], [.pin], fun _ => 4,
      ⟨[()], fun _ => List.mem_cons_self _ _⟩, fun k => ?_, two,
      fun i => by cases i <;> simp, fun s ls i hi => ?_, plays⟩
    · cases k
      rw [parts]
      exact Nat.le_refl 3
    · rw [List.mem_singleton.1 hi]
      exact ends s ls

/-- **The endless board needs two endless parts.** One is not enough and two are. -/
theorem board_needs_two : ¬ Made 1 board ∧ Made 2 board := by
  constructor
  · intro h
    obtain ⟨_, w, here, road⟩ := (made_one (0, 0) board).1 h
    exact board_no_road road
  · refine (made_two (0, 0) board (Nat.le_refl 2)).2 ⟨fun p q h => ?_,
      fun p => packed [p.1, p.2], fun p q e => ?_⟩
    · show (q.1 = p.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨
        (q.2 = p.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))
      have h : (p.1 = q.1 ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
        (p.2 = q.2 ∧ (q.1 = p.1 + 1 ∨ p.1 = q.1 + 1)) := h
      omega
    · have h := packed_inj _ _ e
      simp only [List.cons.injEq, and_true] at h
      exact Prod.ext h.1 h.2

/-- **Infinitely many finite parts make only finite puzzles.** Take a machine with any number of
parts, each with finitely many stops. If it is a puzzle and the position can be told in every legal
state by a look at finitely many parts, then the puzzle has only finitely many positions. -/
theorem finite_of_seen {M : Machine I K} {read : (I → Nat) → P} {stops : I → Nat}
    {step : (I → Nat) → (I → Nat) → Prop} {Z : Puzzle P}
    (ends : ∀ s, M.Legal s → ∀ i, s i < stops i) (see : ∀ s, M.Legal s → M.Seen read s)
    (plays : Plays M.Legal step read Z) : Finite P := by
  obtain ⟨_, _, ps, _, h⟩ := finitely_many ends see
  refine ⟨ps, fun p => ?_⟩
  obtain ⟨s, ls, e⟩ := plays.shows p
  exact e ▸ h s ls

/-- **Puzzles on 0, 1, 2 and so on with short moves.** If no move changes the number of the position
by more than `d` and the moves are reversible, then one endless slider and `4 * (d + 1)` plates are
enough. So are `8 * d` plates if the positions are cut into blocks of `d` and every move stays in
its block or goes to a neighbouring one. -/
theorem short_moves_made {Z : Puzzle Nat} (rev : Z.Reversible) {d : Nat}
    (short : ∀ p q, Z.move p q → q ≤ p + d) : Made 1 Z :=
  (made_one 0 Z).2 ⟨rev, _, _, short_moves fun p q m => ⟨short p q m, short q p (rev p q m)⟩⟩

end EndlessParts

#print axioms EndlessParts.finitely_many
#print axioms EndlessParts.endless_part_needed
#print axioms EndlessParts.lost
#print axioms EndlessParts.plates_enough
#print axioms EndlessParts.road_needed
#print axioms EndlessParts.road_enough
#print axioms EndlessParts.two_endless_enough
#print axioms EndlessParts.three_parts_enough
#print axioms EndlessParts.made_zero
#print axioms EndlessParts.made_one
#print axioms EndlessParts.made_two
#print axioms EndlessParts.board_needs_two
#print axioms EndlessParts.short_moves_made
