-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Three limits that no machine can beat.

Prepend `UniversalPuzzle.lean`. This file uses its pieces, rules, plays and puzzles.

A machine is a collection of pieces with two positions each. Short rules decide which of its states
are legal, the player moves one piece at a time, and a reading tells which position of a puzzle the
machine shows. `UniversalPuzzle.lean` proves that rules about three pieces are enough for every
finite puzzle whose moves can be undone. This file is about what cannot be done with less.

What a player should take away:

1. Rules about two pieces are not enough for every puzzle, and we know exactly when they are. A
   puzzle can be built from them if and only if every closed solution can be shrunk to nothing
   through triangles and squares of the puzzle. So a ring of five positions can never be built from
   such rules, no matter how many pieces there are and how clever the reading is. The same holds for
   the Rubik's Cube.
2. Hidden work cannot be avoided. Suppose that n visible pieces may never be all on, and that the
   rules are short. Then from every state there is a goal that costs hidden moves, and the cost grows
   with n. The exact number is known.
3. Hidden pieces that never have to be moved are of no use. They can be removed.

What is proved:

Part 1, rules about two pieces.
* `closed_of_width` and `rules_of_closed`. Rules about two pieces describe exactly the sets of
  states that contain the majority of every three of their states. This is classical, see below.
* `shown_closed` and `one_of_three_out_of_reach`. What the visible pieces can show is closed under
  majority as well. So "at least one of these three pieces is on" is out of reach, with any number
  of hidden pieces.
* `shortest_play`. If one state can be reached from another, then it can be reached by moving
  exactly the pieces that differ, once each, and no play is shorter.
* `every_loop_shrinks`. If such a machine plays a puzzle, whatever its reading, then every closed
  solution can be changed step by step into the solution without moves. A step adds or removes a
  move there and back, or changes the way around a triangle or a square.
* `two_piece_iff`. This condition is also enough. A finite puzzle is a machine with rules about at
  most two pieces if and only if its moves can be undone and every closed solution shrinks in this
  way.
* `no_odd_loop`. If no three positions of the puzzle are pairwise joined, then the puzzle has no
  closed solution with an odd number of moves. So `ring_of_five` and `petersen_graph`: the ring of
  five positions and the Petersen graph are not such machines.
* `no_big_ring` and `ring_iff`. No ring with five or more positions is such a machine, also not one
  with an even number of positions. Rings of three and four positions are.
* `three_is_least`. Rules about at most w pieces serve every finite puzzle whose moves can be undone
  if and only if w is at least three.
* `no_odd_tally`. A simple way to see that a puzzle cannot be built from rules about two pieces. Mark
  some of the moves so that the small changes never change whether the number of marked moves is odd.
  Then a closed solution with an odd number of marked moves cannot shrink to nothing.
* `rubik_needs_three` and `rubik_iff`. This works for the Rubik's Cube. Mark the quarter turns of the
  top. There is a closed solution of fourteen turns in which the top is turned only once, by a
  quarter. So rules about two pieces are not enough for the cube, and rules about three pieces are.
  A move turns one face by one, two or three quarters. A position is what one sees, the colour on
  every place. `same_colours` proves that the colours show where every sticker is.

Part 2, hidden work. There are n visible pieces, any number of hidden pieces and rules about at most
m + 1 pieces. The machine never shows all visible pieces on.
* `hidden_work`. If from one fixed state every goal "only the piece j is off" can be reached with at
  most r hidden moves, then n is at most m^(r + 1) + 1. `hidden_work_simple` is the rounder bound
  w^(r + 1) for rules about at most w pieces.
* `some_trip_is_long`. So with more visible pieces some goal needs more than r hidden moves.
* `hidden_work_iff`. The bound m^(r + 1) + 1 is exact. For every n from 1 up to this number there is
  a machine with n visible pieces and a state from which every goal needs at most r hidden moves.
  Its rules form a tree in which every piece has m children.

Part 3, useless hidden pieces.
* `no_hidden_piece`. Suppose that the pictures that a machine shows are joined by moves of one
  visible piece at a time, and that each such move can be made in every state without moving a
  hidden piece first. Then the hidden pieces can be fixed once and for all, and the same pictures
  are described by rules about the visible pieces alone that are not longer.
* `hidden_move_needed`, `at_least_one` and `at_least_one_of_four`. So if a puzzle is not described
  by short rules about its visible pieces, then every machine for it has a state in which the player
  must first move a hidden piece. "At least one of four pieces is on" with rules about three pieces
  is an example.

How the proofs work.
Part 1, the limit. Take a closed play and pull all its states towards its start, by taking the
majority of neighbouring states and the start. Each pull replaces two sides of a legal square by the
other two sides. On the puzzle this is a small change around a triangle or a square, or no change.
Part 1, the construction. Start with a machine that has one legal state for every connected part of
the puzzle, and enlarge it again and again. Each time take three copies of the machine and one more
piece. With this piece off, the machine reads as before. With this piece on, the reading is changed
along one walk and nowhere else. In this way a move there and back can be added to a walk, and a walk
can be pulled over a triangle or a square. First add walks until every position is shown, and choose
a state for every position. Then pull the walks between chosen states until neighbouring positions
have chosen states that are one move apart. This is possible because every closed solution shrinks.
Now there may be many separate regions that show the same position. They are joined to the chosen
states one after the other along walks, and this creates no new regions.
Part 2. Give each goal a weight that grows by the factor m with every hidden piece that is set as the
goal needs it. Choose the setting of the hidden pieces for which the sum of all weights is largest.
With all visible pieces on, this setting breaks a rule. Each goal differs from it in a piece of this
rule. If this piece is visible, it serves one goal only. If it is hidden, then not much weight can
differ there, because moving this piece would increase the sum. A rule with m + 1 pieces can
therefore account for a limited weight only, and this bounds the number of goals.
Part 3. Start from any legal state and walk through all pictures without touching a hidden piece.

What is known. That rules about two pieces describe exactly the sets closed under majority goes back
to Schaefer (1978). It is stated in Gopalan, Kolaitis, Maneva and Papadimitriou, "The connectivity
of Boolean satisfiability", https://arxiv.org/abs/cs/0609072, Section 2, and their Lemma 4.3 says
that two solutions of such rules that are joined are as far apart as the number of variables that
differ. The closed solutions of a puzzle, up to the small changes used here, form its discrete
fundamental group. See Proposition 2.2 in Lutz, "Discrete homotopy of token configurations",
https://arxiv.org/abs/2005.13557, which cites Barcelo, Kramer, Laubenbacher and Weaver (2001). So
`two_piece_iff` says that rules about two pieces are enough exactly when this group is trivial. For
shapes instead of puzzles this corresponds to a theorem of Walsh, "Monotone and open mappings on
manifolds. I", Trans. Amer. Math. Soc. 209 (1975), 419-432. It says that a map from a manifold of
dimension at least three to a polyhedron can be deformed into a map onto it with connected fibres if
and only if it is onto on fundamental groups. Only the abstract of that paper was read. The statement
for puzzles, hidden work and useless hidden pieces were not found in print in a short search.

What is not covered. Nothing is proved here about the number of pieces in `two_piece_iff`. On paper, and
not checked by Lean, no bound for it can be computed from the number of positions. For this take the
simplices of a finite complex as positions, and join two of them by a move if one is a face of the
other. Then all closed solutions shrink exactly when every connected part of the complex is simply
connected. By the theorem of Adian and Rabin no algorithm can decide this. With a computable bound one
could decide it by trying all machines. Part 2 counts moves of hidden pieces only, and only for goals
with one visible piece off. All of this is logic. Solid parts, friction and tolerance are not covered.
-/

namespace PuzzleLimits

open UniversalPuzzle

variable {I K P V H : Type}

/-! ### Solutions, rules and tours -/

/-- No rule names more than `w` pieces. -/
def Width (w : Nat) (F : List (Rule I)) : Prop := ∀ c, c ∈ F → c.length ≤ w

/-- A solution from `p` with the list of all its positions, the last one first. -/
inductive Path (Z : Puzzle P) (p : P) : List P → P → Prop
  | stay : Path Z p [p] p
  | move {l q r} : Path Z p l q → Z.move q r → Path Z p (r :: l) r

theorem route_of_path {Z : Puzzle P} {p q : P} {l : List P} (h : Path Z p l q) :
    ∃ k, l.length = k + 1 ∧ Z.Route p k q := by
  induction h with
  | stay => exact ⟨0, rfl, .stay⟩
  | move _ m ih =>
    obtain ⟨k, e, r⟩ := ih
    exact ⟨k + 1, by rw [List.length_cons, e], .move r m⟩

theorem path_of_route {Z : Puzzle P} {p q : P} {k : Nat} (h : Z.Route p k q) :
    ∃ l, l.length = k + 1 ∧ Path Z p l q := by
  induction h with
  | stay => exact ⟨[p], rfl, .stay⟩
  | move _ m ih =>
    obtain ⟨l, e, r⟩ := ih
    exact ⟨_, by rw [List.length_cons, e], .move r m⟩

open Classical in
/-- Write down the new position `q` if it differs from the old position `p`. -/
noncomputable def note (p q : P) (l : List P) : List P := if p = q then l else q :: l

theorem note_same (p : P) (l : List P) : note p p l = l := if_pos rfl

theorem note_new {p q : P} (h : p ≠ q) (l : List P) : note p q l = q :: l := if_neg h

/-- A play together with two lists, each with the last entry first: the pieces that are moved, and
the positions that are shown. -/
inductive Tour (L : (I → Bool) → Prop) (read : (I → Bool) → P) (s : I → Bool) :
    List I → List P → (I → Bool) → Prop
  | stay : L s → Tour L read s [] [read s] s
  | step {l r t u i} : Tour L read s l r t → u i ≠ t i → (∀ j, j ≠ i → u j = t j) → L u →
      Tour L read s (i :: l) (note (read t) (read u) r) u

section Tours

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool} {l l' : List I}
  {r r' : List P} {k m : Nat} {i : I}

theorem Tour.start (T : Tour L read s l r t) : L s := by
  induction T with
  | stay h => exact h
  | step _ _ _ _ ih => exact ih

theorem Tour.finish (T : Tour L read s l r t) : L t := by
  cases T <;> assumption

/-- The first entry of the list is the position that is shown now. -/
theorem Tour.head (T : Tour L read s l r t) : ∃ r', r = read t :: r' := by
  induction T with
  | stay _ => exact ⟨[], rfl⟩
  | @step _ r t u _ _ _ _ _ ih =>
    by_cases e : read t = read u
    · rw [e, note_same, ← e]; exact ih
    · rw [note_new e]; exact ⟨_, rfl⟩

/-- Every play has its two lists. -/
theorem tour_of_play (p : Play L read s k m t) :
    ∃ l r, l.length = m ∧ r.length = k + 1 ∧ Tour L read s l r t := by
  induction p with
  | stay h => exact ⟨[], [read s], rfl, rfl, .stay h⟩
  | @still k m t u _ move h same ih =>
    obtain ⟨l, r, hl, hr, T⟩ := ih
    obtain ⟨i, a, b⟩ := move
    have T' := T.step a b h
    rw [same, note_same] at T'
    exact ⟨i :: l, r, by rw [List.length_cons, hl], hr, T'⟩
  | @turn k m t u _ move h diff ih =>
    obtain ⟨l, r, hl, hr, T⟩ := ih
    obtain ⟨i, a, b⟩ := move
    have T' := T.step a b h
    rw [note_new (Ne.symm diff)] at T'
    exact ⟨i :: l, _, by rw [List.length_cons, hl], by rw [List.length_cons, hr], T'⟩

/-- Every tour is a play. -/
theorem Tour.play (T : Tour L read s l r t) :
    ∃ k, r.length = k + 1 ∧ Play L read s k l.length t := by
  induction T with
  | stay h => exact ⟨0, rfl, .stay h⟩
  | @step l r t u i _ a b h ih =>
    obtain ⟨k, e, p⟩ := ih
    by_cases c : read u = read t
    · rw [c, note_same]
      exact ⟨k, e, .still p ⟨i, a, b⟩ h c⟩
    · rw [note_new (Ne.symm c)]
      exact ⟨k + 1, by rw [List.length_cons, e], .turn p ⟨i, a, b⟩ h c⟩

/-- Two tours can be put together. -/
theorem Tour.trans (T : Tour L read s l r t) (T' : Tour L read t l' r' u) :
    ∃ x, r' = x ++ [read t] ∧ Tour L read s (l' ++ l) (x ++ r) u := by
  induction T' with
  | stay _ => exact ⟨[], rfl, T⟩
  | @step l' r' v u i _ a b h ih =>
    obtain ⟨x, e, T2⟩ := ih
    have T3 := T2.step a b h
    by_cases c : read v = read u
    · rw [c, note_same] at T3
      rw [c, note_same]
      exact ⟨x, e, T3⟩
    · rw [note_new c] at T3
      rw [note_new c]
      exact ⟨read u :: x, by rw [e]; rfl, T3⟩

/-- A piece that is never moved keeps its position. -/
theorem Tour.keeps (T : Tour L read s l r t) (h : ¬ i ∈ l) : t i = s i := by
  induction T with
  | stay _ => rfl
  | @step l _ t u j _ _ b _ ih =>
    have ij : i ≠ j := fun e => h (e ▸ List.mem_cons_self _ _)
    exact (b i ij).trans (ih fun m => h (List.mem_cons_of_mem _ m))

/-- A piece that is moved once changes its position. -/
theorem Tour.flips (T : Tour L read s l r t) (once : l.Nodup) (h : i ∈ l) : t i ≠ s i := by
  induction T with
  | stay _ => exact absurd h (List.not_mem_nil _)
  | @step l _ t u j T a b _ ih =>
    obtain ⟨jl, nd⟩ := List.nodup_cons.1 once
    by_cases ij : i = j
    · subst ij
      rw [← T.keeps jl]
      exact a
    · rw [b i ij]
      exact ih nd ((List.mem_cons.1 h).resolve_left ij)

/-- A tour without repetitions moves exactly the pieces on which its two ends differ. -/
theorem Tour.exactly (T : Tour L read s l r t) (once : l.Nodup) : i ∈ l ↔ t i ≠ s i :=
  ⟨T.flips once, fun h => Classical.byContradiction fun n => h (T.keeps n)⟩

end Tours

/-- A list without repetitions is at most as long as every list that contains its members. -/
theorem nodup_length_le {α : Type} : ∀ {l m : List α}, l.Nodup → (∀ a, a ∈ l → a ∈ m) →
    l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, m, nd, sub => by
    obtain ⟨al, nl⟩ := List.nodup_cons.1 nd
    open Classical in
    have h := nodup_length_le (m := m.filter fun b => decide (b ≠ a)) nl fun b hb =>
      List.mem_filter.2 ⟨sub b (List.mem_cons_of_mem _ hb),
        decide_eq_true fun e => al (e ▸ hb)⟩
    open Classical in
    have h' : (m.filter fun b => decide (b ≠ a)).length < m.length :=
      (List.length_filter_lt_length_iff_exists m).2
        ⟨a, sub a (List.mem_cons_self _ _), by simp⟩
    rw [List.length_cons]
    exact Nat.lt_of_le_of_lt h h'

/-! ### Part 1. Rules about two pieces -/

/-- The value that at least two of three bits have. -/
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- The majority of three states, taken piece by piece. -/
def middle (s t u : I → Bool) : I → Bool := fun i => maj (s i) (t i) (u i)

/-- The set contains the majority of every three of its states. -/
def Closed (L : (I → Bool) → Prop) : Prop := ∀ s t u, L s → L t → L u → L (middle s t u)

theorem maj_left {a b c d : Bool} : a = d → b = d → maj a b c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem maj_outer {a b c d : Bool} : a = d → c = d → maj a b c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem maj_right {a b c d : Bool} : b = d → c = d → maj a b c = d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Rules about two pieces keep majorities.** If three states meet all rules and no rule names
more than two pieces, then their majority meets all rules. -/
theorem closed_of_width {F : List (Rule I)} (two : Width 2 F) : Closed (Meets F) := by
  intro s t u hs ht hu c hc
  obtain ⟨a, ha, ea⟩ := hs c hc
  obtain ⟨b, hb, eb⟩ := ht c hc
  obtain ⟨d, hd, ed⟩ := hu c hc
  have len := two c hc
  have pick : a = b ∨ a = d ∨ b = d := by
    match c, len with
    | [], _ => exact absurd ha (List.not_mem_nil _)
    | [p], _ =>
      rw [List.mem_singleton] at ha hb
      exact Or.inl (ha.trans hb.symm)
    | [p, q], _ =>
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha hb hd
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hd with hd | hd <;>
        subst ha <;> subst hb <;> subst hd <;> simp
    | _ :: _ :: _ :: _, len =>
      simp only [List.length_cons] at len
      omega
  rcases pick with e | e | e
  · subst e
    exact ⟨a, ha, maj_left ea eb⟩
  · subst e
    exact ⟨a, ha, maj_outer ea ed⟩
  · subst e
    exact ⟨b, hb, maj_right eb ed⟩

/-- The positions of some visible pieces that a machine can show are closed under majority. The
hidden pieces may be as many as you like. -/
theorem shown_closed {F : List (Rule K)} (two : Width 2 F) (vis : V → K) :
    Closed fun x : V → Bool => ∃ s, Meets F s ∧ ∀ v, s (vis v) = x v := by
  intro x y z ⟨s, hs, ex⟩ ⟨t, ht, ey⟩ ⟨u, hu, ez⟩
  refine ⟨middle s t u, closed_of_width two s t u hs ht hu, fun v => ?_⟩
  show maj (s (vis v)) (t (vis v)) (u (vis v)) = maj (x v) (y v) (z v)
  rw [ex, ey, ez]

/-- **"At least one of `n` pieces is on" is out of reach for rules about two pieces** when `n` is
at least three, with any number of hidden pieces. -/
theorem one_of_three_out_of_reach {n : Nat} (three : 3 ≤ n) {F : List (Rule K)} (two : Width 2 F)
    (vis : Fin n → K) :
    ¬ ∀ x : Fin n → Bool, (∃ s, Meets F s ∧ ∀ v, s (vis v) = x v) ↔ ∃ v, x v = true := by
  intro all
  have only : ∀ a : Nat, a < n → ∃ s, Meets F s ∧ ∀ v, s (vis v) = decide (v.val = a) :=
    fun a ha => (all fun v => decide (v.val = a)).2 ⟨⟨a, ha⟩, decide_eq_true rfl⟩
  have h := shown_closed two vis _ _ _ (only 0 (by omega)) (only 1 (by omega)) (only 2 (by omega))
  obtain ⟨v, hv⟩ := (all _).1 h
  have hv' : maj (decide (v.val = 0)) (decide (v.val = 1)) (decide (v.val = 2)) = true := hv
  by_cases h0 : v.val = 0
  · simp [maj, h0] at hv'
  · by_cases h1 : v.val = 1
    · simp [maj, h1] at hv'
    · simp [maj, h0, h1] at hv'

section Shortest

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {s t u : I → Bool} {l l' : List I}
  {r : List P} {k k' m : Nat} {i : I}

theorem middle_same (s e : I → Bool) : middle s s e = s := funext fun _ => maj_left rfl rfl

theorem middle_end (s e : I → Bool) : middle s e e = e := funext fun _ => maj_right rfl rfl

/-- A tour from `s` can be pulled towards a legal state `e`. Only the pieces on which `s` and `e`
differ are still moved. -/
theorem Tour.pull (closed : Closed L) {e : I → Bool} (he : L e) (T : Tour L read s l r t) :
    ∃ r', Tour L read s (l.filter fun i => s i != e i) r' (middle s t e) := by
  have hs := T.start
  induction T with
  | stay h =>
    rw [middle_same]
    exact ⟨_, .stay h⟩
  | @step l _ t u i _ a b h ih =>
    obtain ⟨r', T'⟩ := ih
    by_cases same : s i = e i
    · have eq : middle s u e = middle s t e := by
        funext j
        by_cases ij : j = i
        · subst ij
          exact (maj_outer (c := e j) rfl same.symm).trans (maj_outer rfl same.symm).symm
        · show maj (s j) (u j) (e j) = maj (s j) (t j) (e j)
          rw [b j ij]
      rw [eq, List.filter_cons_of_neg (by simp [same])]
      exact ⟨r', T'⟩
    · rw [List.filter_cons_of_pos (by simp [same])]
      refine ⟨_, T'.step ?_ ?_ (closed _ _ _ hs h he)⟩
      · show maj (s i) (u i) (e i) ≠ maj (s i) (t i) (e i)
        revert same a
        cases s i <;> cases e i <;> cases t i <;> cases u i <;> decide
      · intro j ij
        show maj (s j) (u j) (e j) = maj (s j) (t j) (e j)
        rw [b j ij]

/-- If the legal states are closed under majority and two of them are joined by a play, then they
are joined by a play that moves no piece twice. -/
theorem Tour.shortest (closed : Closed L) (T : Tour L read s l r t) :
    ∃ l' r', Tour L read s l' r' t ∧ l'.Nodup := by
  have go : ∀ (n : Nat) {l : List I} {r : List P} {t : I → Bool}, l.length ≤ n →
      Tour L read s l r t → ∃ l' r', Tour L read s l' r' t ∧ l'.Nodup := by
    intro n
    induction n with
    | zero =>
      intro l r t hl T
      have e : l = [] := List.length_eq_zero.1 (Nat.le_zero.1 hl)
      subst e
      exact ⟨[], r, T, List.nodup_nil⟩
    | succ n ih =>
      intro l r t hl T
      obtain ⟨r1, T1⟩ := T.pull closed T.finish
      rw [middle_end] at T1
      have short := List.length_filter_le (fun i => s i != t i) l
      have all : ∀ i, i ∈ l.filter (fun i => s i != t i) → s i ≠ t i := by
        intro i hi
        have := (List.mem_filter.1 hi).2
        simpa using this
      generalize l.filter (fun i => s i != t i) = f at T1 short all
      cases T1 with
      | stay h => exact ⟨[], _, .stay h, List.nodup_nil⟩
      | @step f _ t' _ i T2 a b h =>
        rw [List.length_cons] at short
        obtain ⟨l', r', T', nd⟩ := ih (by omega) T2
        have back : t' i = s i := by
          have h1 := all i (List.mem_cons_self _ _)
          revert h1 a
          cases s i <;> cases t i <;> cases t' i <;> decide
        have new : ¬ i ∈ l' := fun m => T'.flips nd m back
        exact ⟨i :: l', _, T'.step a b h, List.nodup_cons.2 ⟨new, nd⟩⟩
  exact go l.length (Nat.le_refl _) T

end Shortest

/-- **Shortest plays move exactly the pieces that differ, once each.** Take a machine whose rules
name at most two pieces and two states that are joined by some play. Then there is a play between
them that moves every piece on which they differ once and no other piece, and no play between them
has fewer moves. -/
theorem shortest_play {F : List (Rule I)} (two : Width 2 F) {read : (I → Bool) → P}
    {s t : I → Bool} {k m : Nat} (play : Play (Meets F) read s k m t) :
    ∃ (l : List I) (r : List P), l.Nodup ∧ (∀ i, i ∈ l ↔ t i ≠ s i) ∧
      Tour (Meets F) read s l r t ∧ ∀ k m, Play (Meets F) read s k m t → l.length ≤ m := by
  obtain ⟨l, _, _, _, T⟩ := tour_of_play play
  obtain ⟨l', r', T', nd⟩ := T.shortest (closed_of_width two)
  refine ⟨l', r', nd, fun i => T'.exactly nd, T', fun k m p => ?_⟩
  obtain ⟨l2, _, h2, _, T2⟩ := tour_of_play p
  rw [← h2]
  exact nodup_length_le nd fun i hi => Classical.byContradiction fun n =>
    T'.flips nd hi (T2.keeps n)

/-! ### Every reading of a machine with rules about two pieces -/

/-- Each move of a piece keeps the reading or makes a move of the puzzle. -/
def Follows (L : (I → Bool) → Prop) (read : (I → Bool) → P) (Z : Puzzle P) : Prop :=
  ∀ s t, L s → L t → OneMove s t → read s = read t ∨ Z.move (read s) (read t)

/-- A machine that plays a puzzle follows it. -/
theorem follows_of_plays {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {d : Nat}
    (T : Plays L read Z d) : Follows L read Z := by
  intro s t hs ht move
  by_cases e : read s = read t
  · exact Or.inl e
  · have play : Play L read s (0 + 1) (0 + 1) t := .turn (.stay hs) move ht (Ne.symm e)
    have route := (T.same 1 s t hs ht).1 ⟨_, play⟩
    cases route with
    | move r h =>
      cases r with
      | stay => exact Or.inr h

/-- Small changes of a solution. The solution is given by the list of its positions, the last one
first. Two moves that undo each other may be left out (`back`). Two moves may be replaced by one
move with the same ends (`triangle`) or by two other moves with the same ends (`square`). All this may
also be done in reverse and at every place of the solution. -/
inductive Alike (Z : Puzzle P) : List P → List P → Prop
  | refl (l) : Alike Z l l
  | symm {l m} : Alike Z l m → Alike Z m l
  | trans {l m n} : Alike Z l m → Alike Z m n → Alike Z l n
  | cons (p) {l m} : Alike Z l m → Alike Z (p :: l) (p :: m)
  | back {p q} (l) : Z.move p q → Z.move q p → Alike Z (p :: q :: p :: l) (p :: l)
  | triangle {p q r} (l) : Z.move p q → Z.move q r → Z.move p r →
      Alike Z (r :: q :: p :: l) (r :: p :: l)
  | square {p q q' r} (l) : Z.move p q → Z.move q r → Z.move p q' → Z.move q' r →
      Alike Z (r :: q :: p :: l) (r :: q' :: p :: l)

theorem Alike.note {Z : Puzzle P} {l m : List P} (h : Alike Z l m) (p q : P) :
    Alike Z (note p q l) (note p q m) := by
  by_cases e : p = q
  · rw [e, note_same, note_same]; exact h
  · rw [note_new e, note_new e]; exact h.cons q

/-- The two ways around a square of states show solutions that differ by a small change. -/
theorem square_alike {Z : Puzzle P} {c a b v : P} (l : List P)
    (ca : c = a ∨ Z.move c a) (av : a = v ∨ Z.move a v)
    (cb : c = b ∨ Z.move c b) (bv : b = v ∨ Z.move b v) :
    Alike Z (note a v (note c a (c :: l))) (note b v (note c b (c :: l))) := by
  have ne : ∀ {p q : P}, Z.move p q → p ≠ q := fun h e => Z.changes _ (e ▸ h)
  rcases ca with ca | ca <;> rcases av with av | av <;> rcases cb with cb | cb <;>
    rcases bv with bv | bv
  · subst ca; subst av; subst cb; exact .refl _
  · subst ca; subst av; subst cb; exact .refl _
  · subst ca; subst av; subst bv; exact .refl _
  · subst ca; subst av
    rw [note_same, note_same, note_new (ne cb), note_new (ne bv)]
    exact (Alike.back l cb bv).symm
  · subst ca; subst cb; exact .refl _
  · subst ca; subst cb; exact .refl _
  · subst ca; subst bv
    rw [note_same, note_same]
    exact .refl _
  · subst ca
    rw [note_same, note_new (ne av), note_new (ne cb), note_new (ne bv)]
    exact (Alike.triangle l cb bv av).symm
  · subst av; subst cb; subst bv; exact absurd rfl (ne ca)
  · subst av; subst cb; rw [note_same, note_same]; exact .refl _
  · subst av; subst bv; exact .refl _
  · subst av
    rw [note_same, note_new (ne ca), note_new (ne cb), note_new (ne bv)]
    exact (Alike.triangle l cb bv ca).symm
  · subst cb; subst bv
    rw [note_same, note_same, note_new (ne ca), note_new (ne av)]
    exact Alike.back l ca av
  · subst cb
    rw [note_same, note_new (ne ca), note_new (ne av), note_new (ne bv)]
    exact Alike.triangle l ca av bv
  · subst bv
    rw [note_same, note_new (ne ca), note_new (ne av), note_new (ne cb)]
    exact Alike.triangle l ca av cb
  · rw [note_new (ne ca), note_new (ne av), note_new (ne cb), note_new (ne bv)]
    exact Alike.square l ca av cb bv

section Shrinking

variable {L : (I → Bool) → Prop} {read : (I → Bool) → P} {Z : Puzzle P} {s t u v : I → Bool}

/-- Two plays with the same ends that move no piece twice show solutions that differ by small
changes. -/
theorem shortest_alike (closed : Closed L) (follows : Follows L read Z) :
    ∀ (n : Nat) {l l' : List I} {r r' : List P} {v : I → Bool}, l.length = n →
      Tour L read s l r v → Tour L read s l' r' v → l.Nodup → l'.Nodup → Alike Z r r' := by
  intro n
  induction n with
  | zero =>
    intro l l' r r' v hl T T' _ nd'
    have e : l = [] := List.length_eq_zero.1 hl
    subst e
    cases T with
    | stay _ =>
      cases T' with
      | stay _ => exact .refl _
      | step T1 a b h => exact absurd rfl ((T1.step a b h).flips nd' (List.mem_cons_self _ _))
  | succ n ih =>
    intro l l' r r' v hl T T' nd nd'
    have hl' : l'.length = n + 1 := by
      rw [← hl]
      exact Nat.le_antisymm
        (nodup_length_le nd' fun i hi => (T.exactly nd).2 (T'.flips nd' hi))
        (nodup_length_le nd fun i hi => (T'.exactly nd').2 (T.flips nd hi))
    cases T with
    | stay _ => exact absurd hl (by simp)
    | @step m r1 a _ i T1 ai ak hv =>
      cases T' with
      | stay _ => exact absurd hl' (by simp)
      | @step m' r2 b _ j T2 bj bk _ =>
        have vi : v i ≠ s i := (T1.step ai ak hv).flips nd (List.mem_cons_self _ _)
        have vj : v j ≠ s j := (T2.step bj bk hv).flips nd' (List.mem_cons_self _ _)
        rw [List.length_cons] at hl hl'
        obtain ⟨im, nm⟩ := List.nodup_cons.1 nd
        obtain ⟨jm, nm'⟩ := List.nodup_cons.1 nd'
        by_cases ij : i = j
        · -- The last moves are the same.
          subst ij
          have ab : a = b := by
            funext x
            by_cases xi : x = i
            · subst xi
              revert ai bj
              cases a x <;> cases b x <;> cases v x <;> decide
            · rw [← ak x xi, ← bk x xi]
          subst ab
          exact (ih (by omega) T1 T2 nm nm').note _ _
        · -- The majority of the two neighbours and the start is the fourth corner of a square.
          have hc := closed a b s T1.finish T2.finish T1.start
          have aj : v j = a j := ak j (Ne.symm ij)
          have bi : v i = b i := bk i ij
          have cj : middle a b s j = s j := by
            show maj (a j) (b j) (s j) = s j
            revert bj vj
            rw [← aj]
            cases v j <;> cases b j <;> cases s j <;> decide
          have ci : middle a b s i = s i := by
            show maj (a i) (b i) (s i) = s i
            revert ai vi
            rw [← bi]
            cases v i <;> cases a i <;> cases s i <;> decide
          have ca : ∀ x, x ≠ j → middle a b s x = a x := by
            intro x xj
            by_cases xi : x = i
            · subst xi
              rw [ci]
              revert ai vi
              cases v x <;> cases a x <;> cases s x <;> decide
            · exact maj_left rfl ((bk x xj).symm.trans (ak x xi))
          have cb : ∀ x, x ≠ i → middle a b s x = b x := by
            intro x xi
            by_cases xj : x = j
            · subst xj
              rw [cj]
              revert bj vj
              cases v x <;> cases b x <;> cases s x <;> decide
            · exact maj_left ((ak x xi).symm.trans (bk x xj)) rfl
          have aj' : a j ≠ middle a b s j := by rw [cj, ← aj]; exact vj
          have bi' : b i ≠ middle a b s i := by rw [ci, ← bi]; exact vi
          have toC := T1.step aj'.symm ca hc
          obtain ⟨m3, r3, T3, nd3⟩ := toC.shortest closed
          have j3 : ¬ j ∈ m3 := fun h => T3.flips nd3 h cj
          have i3 : ¬ i ∈ m3 := fun h => T3.flips nd3 h ci
          have A := T3.step aj' (fun x h => (ca x h).symm) T1.finish
          have B := T3.step bi' (fun x h => (cb x h).symm) T2.finish
          have hA := ih (by omega) T1 A nm (List.nodup_cons.2 ⟨j3, nd3⟩)
          have hB := ih (by omega) T2 B nm' (List.nodup_cons.2 ⟨i3, nd3⟩)
          obtain ⟨r4, e4⟩ := T3.head
          subst e4
          have sq := square_alike (Z := Z) r4
            (follows _ _ hc T1.finish ⟨j, aj', fun x h => (ca x h).symm⟩)
            (follows _ _ T1.finish hv ⟨i, ai, ak⟩)
            (follows _ _ hc T2.finish ⟨i, bi', fun x h => (cb x h).symm⟩)
            (follows _ _ T2.finish hv ⟨j, bj, bk⟩)
          exact ((hA.note _ _).trans sq).trans (hB.note _ _).symm

/-- Every play shows the same solution, up to small changes, as a play with the same ends that moves
no piece twice. -/
theorem tour_alike (closed : Closed L) (follows : Follows L read Z) {l : List I} {r : List P}
    (T : Tour L read s l r v) :
    ∀ {l' : List I} {r' : List P}, Tour L read s l' r' v → l'.Nodup → Alike Z r r' := by
  induction T with
  | stay h =>
    intro l' r' T' nd'
    exact shortest_alike closed follows 0 (l := []) rfl (.stay h) T' List.nodup_nil nd'
  | @step l r t u i T a b h ih =>
    intro l' r' T' nd'
    by_cases far : u i = s i
    · -- The last move brings a piece back.
      have new : ¬ i ∈ l' := fun m => T'.flips nd' m far
      have back := T'.step (Ne.symm a) (fun j hj => (b j hj).symm) T.finish
      refine ((ih back (List.nodup_cons.2 ⟨new, nd'⟩)).note _ _).trans ?_
      obtain ⟨r1, e⟩ := T'.head
      subst e
      by_cases c : read t = read u
      · rw [c, note_same, note_same]; exact .refl _
      · rw [note_new (Ne.symm c), note_new c]
        have one := (follows _ _ h T.finish
          ⟨i, Ne.symm a, fun j hj => (b j hj).symm⟩).resolve_left (Ne.symm c)
        have two := (follows _ _ T.finish h ⟨i, a, b⟩).resolve_left c
        exact Alike.back _ one two
    · -- The last move leads away from the start.
      obtain ⟨l2, r2, T2, nd2⟩ := T.shortest closed
      have ti : t i = s i := by
        revert a far
        cases u i <;> cases t i <;> cases s i <;> decide
      have new : ¬ i ∈ l2 := fun m => T2.flips nd2 m ti
      exact ((ih T2 nd2).note _ _).trans (shortest_alike closed follows _ rfl (T2.step a b h) T'
        (List.nodup_cons.2 ⟨new, nd2⟩) nd')

end Shrinking

/-- A machine that plays a puzzle can follow every solution position by position, from every legal
state that shows its start to every legal state that shows its end. -/
theorem lift_path {L : (K → Bool) → Prop} {read : (K → Bool) → P} {Z : Puzzle P} {d : Nat}
    (T : Plays L read Z d) {p q : P} {r : List P} (path : Path Z p r q) :
    ∀ {s t : K → Bool}, L s → read s = p → L t → read t = q → ∃ l, Tour L read s l r t := by
  have one : ∀ {k : Nat} {s t : K → Bool}, L s → L t → Z.Route (read s) k (read t) →
      ∃ l r, r.length = k + 1 ∧ Tour L read s l r t := by
    intro k s t hs ht route
    obtain ⟨m, play⟩ := (T.same k s t hs ht).2 route
    obtain ⟨l, r, _, e, tour⟩ := tour_of_play play
    exact ⟨l, r, e, tour⟩
  induction path with
  | stay =>
    intro s t hs es ht et
    obtain ⟨l, r, e, tour⟩ := one (k := 0) hs ht (by rw [es, et]; exact .stay)
    obtain ⟨r', e'⟩ := tour.head
    subst e'
    have e2 : r' = [] := List.length_eq_zero.1 (by rw [List.length_cons] at e; omega)
    subst e2
    rw [et] at tour
    exact ⟨l, tour⟩
  | @move r q q' _ move ih =>
    intro s t hs es ht et
    obtain ⟨t', ht', et'⟩ := T.shows q
    obtain ⟨l, tour⟩ := ih hs es ht' et'
    obtain ⟨l', r', e, tour'⟩ := one (k := 1) ht' ht (by rw [et', et]; exact .move .stay move)
    obtain ⟨x, ex, all⟩ := tour.trans tour'
    obtain ⟨r2, e2⟩ := tour'.head
    have len : x.length = 1 := by
      rw [ex, List.length_append] at e
      simp only [List.length_cons, List.length_nil] at e
      omega
    match x, len, ex, all with
    | [y], _, ex, all =>
      rw [ex] at e2
      have e3 : y = read t := (List.cons.inj e2).1
      rw [e3, et] at all
      exact ⟨_, all⟩

/-- **Main point of Part 1.** Take a machine whose legal states are closed under majority, for
instance because its rules name at most two pieces, and any reading whatever. If the machine plays
the puzzle `Z`, then every closed solution of `Z` can be shrunk to nothing by small changes. -/
theorem every_loop_shrinks {L : (K → Bool) → Prop} (closed : Closed L) {read : (K → Bool) → P}
    {Z : Puzzle P} {d : Nat} (T : Plays L read Z d) {p : P} {r : List P} (loop : Path Z p r p) :
    Alike Z r [p] := by
  obtain ⟨s, hs, e⟩ := T.shows p
  obtain ⟨l, tour⟩ := lift_path T loop hs e hs e
  have h := tour_alike closed (follows_of_plays T) tour (.stay hs) List.nodup_nil
  rw [e] at h
  exact h

/-! ### Odd loops -/

/-- No three positions are pairwise joined by moves. -/
def NoTriangle (Z : Puzzle P) : Prop := ∀ a b c, Z.move a b → Z.move b c → Z.move c a → False

/-- Without triangles the small changes keep the parity of the number of moves. -/
theorem Alike.parity {Z : Puzzle P} (undo : Z.Undoable) (free : NoTriangle Z) {l m : List P}
    (h : Alike Z l m) : l.length % 2 = m.length % 2 := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons p _ ih => rw [List.length_cons, List.length_cons]; omega
  | back l _ _ => simp only [List.length_cons]; omega
  | triangle l a b c => exact (free _ _ _ a b (undo _ _ c)).elim
  | square l _ _ _ _ => simp only [List.length_cons]

/-- Suppose that the legal states are closed under majority and that the machine plays a puzzle in
which no three positions are pairwise joined by moves. Then every play that comes back to its first
state changes the reading an even number of times, and every solution that comes back to its first
position has an even number of moves. -/
theorem even_loops {L : (K → Bool) → Prop} (closed : Closed L) {read : (K → Bool) → P}
    {Z : Puzzle P} {d : Nat} (T : Plays L read Z d) (free : NoTriangle Z) :
    (∀ s k m, Play L read s k m s → k % 2 = 0) ∧ ∀ p k, Z.Route p k p → k % 2 = 0 := by
  have undo := undoable_of_plays T
  constructor
  · intro s k m play
    obtain ⟨l, r, _, e, tour⟩ := tour_of_play play
    have h := (tour_alike closed (follows_of_plays T) tour (.stay tour.start)
      List.nodup_nil).parity undo free
    rw [e, List.length_cons, List.length_nil] at h
    omega
  · intro p k route
    obtain ⟨r, e, path⟩ := path_of_route route
    have h := (every_loop_shrinks closed T path).parity undo free
    rw [e, List.length_cons, List.length_nil] at h
    omega

/-- **Odd loops are out of reach for rules about two pieces, whatever the reading.** A puzzle with a
closed solution of odd length and without three positions that are pairwise joined by moves is not a
machine whose rules name at most two pieces. The number of pieces and the reading do not matter. -/
theorem no_odd_loop {Z : Puzzle P} (free : NoTriangle Z) {p : P} {k : Nat}
    (route : Z.Route p k p) (odd : k % 2 = 1) {F : List (Rule K)} (two : Width 2 F)
    (read : (K → Bool) → P) (d : Nat) : ¬ Plays (Meets F) read Z d := by
  intro T
  have h := (even_loops (closed_of_width two) T free).2 p k route
  omega

/-! ### Rings -/

/-- `q` comes right after `p` on a ring of `n` positions. -/
def Next {n : Nat} (p q : Fin n) : Prop := q.val = p.val + 1 ∨ (p.val + 1 = n ∧ q.val = 0)

instance {n : Nat} (p q : Fin n) : Decidable (Next p q) := inferInstanceAs (Decidable (_ ∨ _))

/-- `n` positions in a ring. A move goes to one of the two neighbours. -/
def ring (n : Nat) : Puzzle (Fin n) where
  move p q := p ≠ q ∧ (Next p q ∨ Next q p)
  changes _ h := h.1 rfl

instance {n : Nat} (p q : Fin n) : Decidable ((ring n).move p q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem ring_undoable (n : Nat) : (ring n).Undoable := fun _ _ h => ⟨h.1.symm, h.2.symm⟩

/-- A step forward counts `1` and a step back counts `-1`. -/
def way {n : Nat} (p q : Fin n) : Int := if Next p q then 1 else -1

/-- How many steps forward a solution makes in all. The last position comes first. -/
def wind {n : Nat} : List (Fin n) → Int
  | [] => 0
  | [_] => 0
  | q :: p :: l => way p q + wind (p :: l)

theorem way_eq {n : Nat} {p q : Fin n} (h : (ring n).move p q) :
    (way p q = 1 ∧ (q.val = p.val + 1 ∨ (p.val + 1 = n ∧ q.val = 0))) ∨
    (way p q = -1 ∧ (p.val = q.val + 1 ∨ (q.val + 1 = n ∧ p.val = 0))) := by
  by_cases c : Next p q
  · exact Or.inl ⟨if_pos c, c⟩
  · exact Or.inr ⟨if_neg c, h.2.resolve_left c⟩

/-- On a ring of at least five positions small changes keep the number of steps forward. -/
theorem Alike.wind {n : Nat} (big : 5 ≤ n) {l m : List (Fin n)} (h : Alike (ring n) l m) :
    l.head? = m.head? ∧ wind l = wind m := by
  induction h with
  | refl _ => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih1.2.trans ih2.2⟩
  | @cons p l m _ ih =>
    refine ⟨rfl, ?_⟩
    obtain ⟨h1, h2⟩ := ih
    cases l with
    | nil =>
      cases m with
      | nil => rfl
      | cons y m => exact absurd h1 (by simp)
    | cons x l =>
      cases m with
      | nil => exact absurd h1 (by simp)
      | cons y m =>
        have e : x = y := Option.some.inj h1
        subst e
        show way x p + PuzzleLimits.wind (x :: l) = way x p + PuzzleLimits.wind (x :: m)
        rw [h2]
  | @back p q l a b =>
    refine ⟨rfl, ?_⟩
    show way q p + (way p q + PuzzleLimits.wind (p :: l)) = PuzzleLimits.wind (p :: l)
    have h1 := way_eq a
    have h2 := way_eq b
    have := p.isLt
    have := q.isLt
    omega
  | @triangle p q r l a b c =>
    have h1 := way_eq a
    have h2 := way_eq b
    have h3 := way_eq c
    have := p.isLt
    have := q.isLt
    have := r.isLt
    omega
  | @square p q q' r l a b c d =>
    refine ⟨rfl, ?_⟩
    show way q r + (way p q + PuzzleLimits.wind (p :: l)) =
      way q' r + (way p q' + PuzzleLimits.wind (p :: l))
    have h1 := way_eq a
    have h2 := way_eq b
    have h3 := way_eq c
    have h4 := way_eq d
    have := p.isLt
    have := q.isLt
    have := q'.isLt
    have := r.isLt
    omega

theorem Path.head {Z : Puzzle P} {p q : P} {r : List P} (h : Path Z p r q) :
    ∃ r', r = q :: r' := by
  cases h with
  | stay => exact ⟨[], rfl⟩
  | move _ _ => exact ⟨_, rfl⟩

/-- Once around the ring is a closed solution with `n` steps forward. -/
theorem ring_round {n : Nat} (big : 5 ≤ n) :
    ∃ r, Path (ring n) ⟨0, by omega⟩ r ⟨0, by omega⟩ ∧ wind r = n := by
  have go : ∀ k (hk : k < n), ∃ r, Path (ring n) ⟨0, by omega⟩ r ⟨k, hk⟩ ∧ wind r = k := by
    intro k
    induction k with
    | zero => intro hk; exact ⟨[⟨0, hk⟩], .stay, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, path, e⟩ := ih (by omega)
      obtain ⟨r', e'⟩ := path.head
      have next : Next (n := n) ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      refine ⟨_, .move path ⟨fun c => ?_, Or.inl next⟩, ?_⟩
      · have c' := congrArg Fin.val c
        have c'' : k = k + 1 := c'
        omega
      · subst e'
        show way _ _ + wind _ = _
        rw [e]
        unfold way
        rw [if_pos next]
        omega
  obtain ⟨r, path, e⟩ := go (n - 1) (by omega)
  obtain ⟨r', e'⟩ := path.head
  have next : Next (n := n) ⟨n - 1, by omega⟩ ⟨0, by omega⟩ :=
    Or.inr ⟨by show n - 1 + 1 = n; omega, rfl⟩
  refine ⟨_, .move path ⟨fun c => ?_, Or.inl next⟩, ?_⟩
  · have c' : n - 1 = 0 := congrArg Fin.val c
    omega
  · subst e'
    show way _ _ + wind _ = _
    rw [e]
    unfold way
    rw [if_pos next]
    omega

/-- **No ring of five or more positions is a machine with rules about two pieces**, whatever its
pieces, its rules and its reading are. -/
theorem no_big_ring {n : Nat} (big : 5 ≤ n) {F : List (Rule K)} (two : Width 2 F)
    (read : (K → Bool) → Fin n) (d : Nat) : ¬ Plays (Meets F) read (ring n) d := by
  intro T
  obtain ⟨r, path, e⟩ := ring_round big
  have h := ((every_loop_shrinks (closed_of_width two) T path).wind big).2
  rw [e] at h
  have h' : (n : Int) = 0 := h
  omega

/-- A machine plays a puzzle if it can show every position, if it follows the puzzle, if states with
the same reading are joined by at most `d` hidden moves, and if every move of the puzzle is made
somewhere by one move of a piece. -/
theorem plays_of_cover {L : (K → Bool) → Prop} {read : (K → Bool) → P} {Z : Puzzle P} {d : Nat}
    (shows : ∀ p, ∃ s, L s ∧ read s = p) (follows : Follows L read Z)
    (inside : ∀ s t, L s → L t → read s = read t → ∃ m, m ≤ d ∧ Play L read s 0 m t)
    (across : ∀ p q, Z.move p q → ∃ s t, L s ∧ L t ∧ read s = p ∧ read t = q ∧ OneMove s t) :
    Plays L read Z (d + 1) := by
  have sound : ∀ {k m s t}, Play L read s k m t → Z.Route (read s) k (read t) := by
    intro k m s t play
    induction play with
    | stay _ => exact .stay
    | still _ _ _ r ih => rw [r]; exact ih
    | turn p move h r ih =>
      exact .move ih ((follows _ _ p.finish h move).resolve_left (Ne.symm r))
  have follow : ∀ {k p q}, Z.Route p k q → ∀ s, L s → read s = p →
      ∃ t m, L t ∧ read t = q ∧ m ≤ k * (d + 1) ∧ Play L read s k m t := by
    intro k p q route
    induction route with
    | stay => intro s hs e; exact ⟨s, 0, hs, e, Nat.zero_le _, .stay hs⟩
    | move _ mv ih =>
      intro s hs e
      obtain ⟨t, m, ht, et, hm, play⟩ := ih s hs e
      obtain ⟨a, b, ha, hb, ea, eb, one⟩ := across _ _ mv
      obtain ⟨m', hm', play'⟩ := inside t a ht ha (et.trans ea.symm)
      have ne : read b ≠ read a := fun c => by
        rw [ea, eb] at c
        rw [c] at mv
        exact Z.changes _ mv
      refine ⟨b, m + m' + 1, hb, eb, ?_, .turn (play.trans play') one hb ne⟩
      rw [Nat.succ_mul]
      omega
  have complete : ∀ k s t, L s → L t → Z.Route (read s) k (read t) →
      ∃ m, m ≤ (k + 3) * (d + 1) ∧ Play L read s k m t := by
    intro k s t hs ht route
    obtain ⟨t', m, ht', e, hm, play⟩ := follow route s hs rfl
    obtain ⟨m', hm', play'⟩ := inside t' t ht' ht e
    refine ⟨m + m', ?_, play.trans play'⟩
    rw [Nat.add_mul]
    omega
  exact ⟨shows, fun k s t hs ht => ⟨fun ⟨_, play⟩ => sound play, fun route =>
    let ⟨m, _, play⟩ := complete k s t hs ht route
    ⟨m, play⟩⟩, complete⟩

/-- Two free pieces without any rule, read by a table with four entries. The hypotheses speak about
the table only. -/
theorem plays_of_table {n : Nat} (g : Bool → Bool → Fin n) {Z : Puzzle (Fin n)}
    (shows : ∀ p, ∃ a b, g a b = p)
    (row : ∀ a b, g a b = g (!a) b ∨ Z.move (g a b) (g (!a) b))
    (column : ∀ a b, g a b = g a (!b) ∨ Z.move (g a b) (g a (!b)))
    (inside : ∀ a b a' b', g a b = g a' b' → a = a' ∨ b = b')
    (across : ∀ p q, Z.move p q → ∃ a b, g a b = p ∧ (g (!a) b = q ∨ g a (!b) = q)) :
    Plays (Meets ([] : List (Rule Bool))) (fun s => g (s false) (s true)) Z 2 := by
  -- The state with the pieces at `a` and `b`, and its two kinds of moves.
  have state : ∀ s : Bool → Bool, s = fun i => bif i then s true else s false := fun s =>
    funext fun i => by cases i <;> rfl
  have left : ∀ a b : Bool, OneMove (fun i : Bool => bif i then b else a)
      (fun i => bif i then b else !a) := fun a b =>
    ⟨false, by show (!a) ≠ a; cases a <;> decide, fun j h => by
      cases j with
      | false => exact absurd rfl h
      | true => rfl⟩
  have right : ∀ a b : Bool, OneMove (fun i : Bool => bif i then b else a)
      (fun i => bif i then !b else a) := fun a b =>
    ⟨true, by show (!b) ≠ b; cases b <;> decide, fun j h => by
      cases j with
      | true => exact absurd rfl h
      | false => rfl⟩
  refine plays_of_cover (d := 1) (fun p => ?_) (fun s t _ _ one => ?_)
    (fun s t _ _ e => ?_) (fun p q mv => ?_)
  · obtain ⟨a, b, e⟩ := shows p
    exact ⟨fun i => bif i then b else a, meets_nil, e⟩
  · obtain ⟨i, ne, rest⟩ := one
    cases i with
    | false =>
      have e1 : t true = s true := rest true (by simp)
      have e2 : t false = !s false := by
        revert ne
        cases s false <;> cases t false <;> decide
      show g (s false) (s true) = g (t false) (t true) ∨ Z.move _ (g (t false) (t true))
      rw [e1, e2]
      exact row _ _
    | true =>
      have e1 : t false = s false := rest false (by simp)
      have e2 : t true = !s true := by
        revert ne
        cases s true <;> cases t true <;> decide
      show g (s false) (s true) = g (t false) (t true) ∨ Z.move _ (g (t false) (t true))
      rw [e1, e2]
      exact column _ _
  · have e' : g (s false) (s true) = g (t false) (t true) := e
    have near := inside _ _ _ _ e'
    have same : ∀ h : s = t, ∃ m, m ≤ 1 ∧
        Play (Meets ([] : List (Rule Bool))) (fun s => g (s false) (s true)) s 0 m t := fun h => by
      subst h
      exact ⟨0, by omega, .stay meets_nil⟩
    rcases near with h | h
    · by_cases c : s true = t true
      · exact same (by rw [state s, state t, h, c])
      · refine ⟨1, Nat.le_refl _, .still (.stay meets_nil) ⟨true, Ne.symm c, fun j hj => ?_⟩
          meets_nil e.symm⟩
        cases j with
        | true => exact absurd rfl hj
        | false => exact h.symm
    · by_cases c : s false = t false
      · exact same (by rw [state s, state t, h, c])
      · refine ⟨1, Nat.le_refl _, .still (.stay meets_nil) ⟨false, Ne.symm c, fun j hj => ?_⟩
          meets_nil e.symm⟩
        cases j with
        | false => exact absurd rfl hj
        | true => exact h.symm
  · obtain ⟨a, b, e, h⟩ := across p q mv
    rcases h with h | h
    · exact ⟨_, _, meets_nil, meets_nil, e, h, left a b⟩
    · exact ⟨_, _, meets_nil, meets_nil, e, h, right a b⟩

/-- Rings of three and of four positions are machines with two free pieces and no rule at all. -/
theorem small_ring : (∃ read, Plays (Meets ([] : List (Rule Bool))) read (ring 3) 2) ∧
    ∃ read, Plays (Meets ([] : List (Rule Bool))) read (ring 4) 2 := by
  constructor
  · let g : Bool → Bool → Fin 3 := fun a b => bif b then 2 else bif a then 1 else 0
    exact ⟨_, plays_of_table g (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  · let g : Bool → Bool → Fin 4 := fun a b => bif b then bif a then 2 else 3 else bif a then 1 else 0
    exact ⟨_, plays_of_table g (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- **The ring of five positions is not a machine with rules about two pieces**, whatever its pieces,
its rules and its reading are. -/
theorem ring_of_five {F : List (Rule K)} (two : Width 2 F) (read : (K → Bool) → Fin 5) (d : Nat) :
    ¬ Plays (Meets F) read (ring 5) d := no_big_ring (Nat.le_refl 5) two read d

/-- **Which rings can be built with rules about two pieces?** Exactly the rings of three and of four
positions. -/
theorem ring_iff {n : Nat} (three : 3 ≤ n) :
    (∃ (K : Type) (F : List (Rule K)) (read : (K → Bool) → Fin n) (d : Nat),
      Width 2 F ∧ Plays (Meets F) read (ring n) d) ↔ n ≤ 4 := by
  constructor
  · intro ⟨K, F, read, d, two, plays⟩
    refine Classical.byContradiction fun big => ?_
    exact no_big_ring (by omega) two read d plays
  · intro four
    have none : Width 2 ([] : List (Rule Bool)) := fun _ h => absurd h (List.not_mem_nil _)
    by_cases h : n = 3
    · subst h
      obtain ⟨read, plays⟩ := small_ring.1
      exact ⟨Bool, [], read, 2, none, plays⟩
    · have h4 : n = 4 := by omega
      subst h4
      obtain ⟨read, plays⟩ := small_ring.2
      exact ⟨Bool, [], read, 2, none, plays⟩

/-- The Petersen graph: an outer ring of five positions, an inner star of five positions, and a move
between `i` outside and `i` inside. -/
def petersen : Puzzle (Fin 5 × Bool) where
  move p q := match p.2, q.2 with
    | false, false => q.1 = p.1 + 1 ∨ p.1 = q.1 + 1
    | true, true => q.1 = p.1 + 2 ∨ p.1 = q.1 + 2
    | _, _ => p.1 = q.1
  changes := by
    intro ⟨i, b⟩
    cases b
    · exact (by decide : ∀ i : Fin 5, ¬ (i = i + 1 ∨ i = i + 1)) i
    · exact (by decide : ∀ i : Fin 5, ¬ (i = i + 2 ∨ i = i + 2)) i

theorem petersen_undoable : petersen.Undoable := by
  intro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c
  · exact Or.symm h
  · exact Eq.symm h
  · exact Eq.symm h
  · exact Or.symm h

theorem petersen_free : NoTriangle petersen := by
  have outer : ∀ a b c : Fin 5, (b = a + 1 ∨ a = b + 1) → (c = b + 1 ∨ b = c + 1) →
    (a = c + 1 ∨ c = a + 1) → False := by decide
  have inner : ∀ a b c : Fin 5, (b = a + 2 ∨ a = b + 2) → (c = b + 2 ∨ b = c + 2) →
    (a = c + 2 ∨ c = a + 2) → False := by decide
  have one : ∀ a : Fin 5, ¬ (a = a + 1 ∨ a = a + 1) := by decide
  have two : ∀ a : Fin 5, ¬ (a = a + 2 ∨ a = a + 2) := by decide
  intro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ h1 h2 h3
  cases a <;> cases b <;> cases c
  · exact outer i j k h1 h2 h3
  · have e1 : j = k := h2
    have e2 : k = i := h3
    subst e1; subst e2
    exact one _ h1
  · have e1 : i = j := h1
    have e2 : j = k := h2
    subst e1; subst e2
    exact one _ h3
  · have e1 : i = j := h1
    have e2 : k = i := h3
    subst e1; subst e2
    exact two _ h2
  · have e1 : i = j := h1
    have e2 : k = i := h3
    subst e1; subst e2
    exact one _ h2
  · have e1 : i = j := h1
    have e2 : j = k := h2
    subst e1; subst e2
    exact two _ h3
  · have e1 : j = k := h2
    have e2 : k = i := h3
    subst e1; subst e2
    exact two _ h1
  · exact inner i j k h1 h2 h3

/-- **The Petersen graph is not a machine with rules about two pieces.** -/
theorem petersen_graph {F : List (Rule K)} (two : Width 2 F) (read : (K → Bool) → Fin 5 × Bool)
    (d : Nat) : ¬ Plays (Meets F) read petersen d := by
  have round : petersen.Route (0, false) 5 (0, false) :=
    .move (q := (4, false)) (.move (q := (3, false)) (.move (q := (2, false))
      (.move (q := (1, false)) (.move (q := (0, false)) .stay (Or.inl rfl)) (Or.inl rfl))
      (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)
  exact no_odd_loop petersen_free round rfl two read d

/-- **Three is the least number of pieces per rule that serves every puzzle.** Machines whose rules
name at most `w` pieces play every finite puzzle with undoable moves exactly when `w` is at least
three. -/
theorem three_is_least (w : Nat) :
    (∀ (P : Type) (_ : Listed P) (_ : P) (Z : Puzzle P), Z.Undoable →
      ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
        Width w F ∧ Plays (Meets F) read Z d) ↔ 3 ≤ w := by
  constructor
  · intro all
    refine Classical.byContradiction fun small => ?_
    obtain ⟨K, _, F, read, d, short, plays⟩ :=
      all (Fin 5) ⟨fins 5, fins_complete 5⟩ 0 (ring 5) (ring_undoable 5)
    exact ring_of_five (fun c hc => Nat.le_trans (short c hc) (by omega)) read d plays
  · intro big P _ start Z undo
    obtain ⟨K, lk, F, read, d, short, plays⟩ := (machine_iff_undoable P start Z).1 undo
    exact ⟨K, lk, F, read, d, fun c hc => Nat.le_trans (short c hc) big, plays⟩

/-! ### Exactly which puzzles can be built with rules about two pieces -/

/-- A walk through legal states. The first list has its states and the second list has the positions
that it shows, each with the last entry first. -/
inductive Walk (L : (K → Bool) → Prop) (read : (K → Bool) → P) (s : K → Bool) :
    List (K → Bool) → List P → (K → Bool) → Prop
  | stay : L s → Walk L read s [s] [read s] s
  | step {l r t u} : Walk L read s l r t → OneMove t u → L u →
      Walk L read s (u :: l) (note (read t) (read u) r) u

/-- Some walk from `s` to `t` shows the positions `r`, the last one first. -/
def Shows (L : (K → Bool) → Prop) (read : (K → Bool) → P) (s : K → Bool) (r : List P)
    (t : K → Bool) : Prop := ∃ l, Walk L read s l r t

section Walks

variable {L : (K → Bool) → Prop} {read : (K → Bool) → P} {Z : Puzzle P} {s t u : K → Bool}
  {l : List (K → Bool)} {r r' : List P} {p : P}

theorem Walk.end_mem {l : List (K → Bool)} (w : Walk L read s l r t) : t ∈ l := by
  cases w <;> exact List.mem_cons_self _ _

theorem Walk.start (w : Walk L read s l r t) : L s := by
  induction w with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.finish (w : Walk L read s l r t) : L t := by
  cases w <;> assumption

theorem Walk.head (w : Walk L read s l r t) : ∃ r', r = read t :: r' := by
  induction w with
  | stay => exact ⟨[], rfl⟩
  | @step _ r t u _ _ _ ih =>
    obtain ⟨r', e⟩ := ih
    by_cases h : read t = read u
    · exact ⟨r', by rw [h, note_same, e, h]⟩
    · exact ⟨r, note_new h r⟩

/-- Every state on a walk is legal and shows one of the positions of the walk. It is also the end of
a shorter walk. -/
theorem Walk.part (w : Walk L read s l r t) : ∀ m, m ∈ l → L m ∧ read m ∈ r ∧
    ∃ l' r', Walk L read s l' r' m ∧ (∀ x, x ∈ l' → x ∈ l) ∧ ∀ x, x ∈ r' → x ∈ r := by
  induction w with
  | stay h =>
    intro m hm
    rw [List.mem_singleton] at hm
    subst hm
    exact ⟨h, List.mem_cons_self _ _, _, _, .stay h, fun _ => id, fun _ => id⟩
  | @step l r t u w move hu ih =>
    intro m hm
    have sub : ∀ x, x ∈ r → x ∈ note (read t) (read u) r := fun x hx => by
      by_cases h : read t = read u
      · rw [h, note_same]; exact hx
      · rw [note_new h]; exact List.mem_cons_of_mem _ hx
    rcases List.mem_cons.1 hm with e | e
    · subst e
      refine ⟨hu, ?_, _, _, .step w move hu, fun _ => id, fun _ => id⟩
      obtain ⟨r', e⟩ := (Walk.step w move hu).head
      rw [e]
      exact List.mem_cons_self _ _
    · obtain ⟨h1, h2, l', r', w', h3, h4⟩ := ih m e
      exact ⟨h1, sub _ h2, l', r', w', fun x hx => List.mem_cons_of_mem _ (h3 x hx),
        fun x hx => sub x (h4 x hx)⟩

theorem Shows.start (h : Shows L read s r t) : L s := let ⟨_, w⟩ := h; w.start

theorem Shows.finish (h : Shows L read s r t) : L t := let ⟨_, w⟩ := h; w.finish

theorem Shows.refl (h : L s) : Shows L read s [read s] s := ⟨_, .stay h⟩

theorem Shows.step (h : Shows L read s r t) (move : OneMove t u) (hu : L u) :
    Shows L read s (note (read t) (read u) r) u := let ⟨_, w⟩ := h; ⟨_, .step w move hu⟩

theorem Shows.one (ht : L t) (move : OneMove t u) (hu : L u) :
    Shows L read t (note (read t) (read u) [read t]) u := (Shows.refl ht).step move hu

/-- Walks can be put together. The second list ends with the position where the first walk stops. -/
theorem Shows.after (h : Shows L read t r' u) : ∃ r0, r' = r0 ++ [read t] ∧
    ∀ s r, Shows L read s r t → Shows L read s (r0 ++ r) u := by
  obtain ⟨l, w⟩ := h
  induction w with
  | stay _ => exact ⟨[], rfl, fun _ _ => id⟩
  | @step _ r' t1 u _ move hu ih =>
    obtain ⟨r0, e, all⟩ := ih
    by_cases h : read t1 = read u
    · refine ⟨r0, by rw [h, note_same, e], fun s r hs => ?_⟩
      have := (all s r hs).step move hu
      rw [h, note_same] at this
      exact this
    · refine ⟨read u :: r0, by rw [note_new h, e]; rfl, fun s r hs => ?_⟩
      have := (all s r hs).step move hu
      rw [note_new h] at this
      exact this

theorem Shows.trans {r0 : List P} (h : Shows L read s r t) (h' : Shows L read t (r0 ++ [p]) u) :
    Shows L read s (r0 ++ r) u := by
  obtain ⟨r1, e, all⟩ := h'.after
  have := (List.append_inj' e rfl).1
  rw [this]
  exact all s r h

theorem Shows.last (h : Shows L read t r' u) : ∃ r0, r' = r0 ++ [read t] :=
  let ⟨r0, e, _⟩ := h.after; ⟨r0, e⟩

theorem Shows.head (h : Shows L read s r t) : ∃ r', r = read t :: r' := let ⟨_, w⟩ := h; w.head

/-- A walk can be cut at each position that it shows. -/
theorem Shows.cut {r1 r2 : List P} (h : Shows L read s (r1 ++ p :: r2) t) :
    ∃ a, Shows L read s (p :: r2) a ∧ Shows L read a (r1 ++ [p]) t := by
  obtain ⟨l, w⟩ := h
  generalize e : r1 ++ p :: r2 = r at w
  induction w generalizing r1 with
  | stay h =>
    cases r1 with
    | nil =>
      obtain ⟨e1, e2⟩ := List.cons.inj e
      subst e1; subst e2
      exact ⟨s, .refl h, .refl h⟩
    | cons y r1 => simp at e
  | @step l r t u w move hu ih =>
    by_cases h : read t = read u
    · rw [h, note_same] at e
      obtain ⟨a, h1, h2⟩ := ih e
      have h3 := h2.step move hu
      rw [h, note_same] at h3
      exact ⟨a, h1, h3⟩
    · rw [note_new h] at e
      cases r1 with
      | nil =>
        have whole : Shows L read s (note (read t) (read u) r) u := ⟨_, .step w move hu⟩
        rw [note_new h, ← e] at whole
        obtain ⟨e1, _⟩ := List.cons.inj e
        refine ⟨u, whole, ?_⟩
        rw [e1]
        exact .refl hu
      | cons y r1 =>
        obtain ⟨e1, e2⟩ := List.cons.inj e
        obtain ⟨a, h1, h2⟩ := ih e2
        have h3 := h2.step move hu
        rw [note_new h] at h3
        rw [e1]
        exact ⟨a, h1, h3⟩

/-- A walk can be walked backwards. -/
theorem Shows.symm (h : Shows L read s r t) : Shows L read t r.reverse s := by
  obtain ⟨l, w⟩ := h
  induction w with
  | stay h => exact .refl h
  | @step l r t u w move hu ih =>
    have back := Shows.one (read := read) hu move.symm w.finish
    obtain ⟨r0, e⟩ := w.head
    rw [e, List.reverse_cons] at ih
    have all := back.trans ih
    by_cases h : read t = read u
    · rw [h, note_same] at all
      rw [h, note_same, e, List.reverse_cons, h]
      exact all
    · rw [note_new (Ne.symm h)] at all
      rw [note_new h, e, List.reverse_cons, List.reverse_cons, List.append_assoc]
      exact all

/-- The positions of a walk are a solution of the puzzle. -/
theorem Shows.path (follows : Follows L read Z) (h : Shows L read s r t) :
    Path Z (read s) r (read t) := by
  obtain ⟨l, w⟩ := h
  induction w with
  | stay => exact .stay
  | @step l r t u w move hu ih =>
    by_cases h : read t = read u
    · rw [h, note_same, ← h]; exact ih
    · rw [note_new h]
      exact .move ih ((follows t u w.finish hu move).resolve_left h)

/-- Two states that are joined by a walk on which the reading never changes. -/
def Together (L : (K → Bool) → Prop) (read : (K → Bool) → P) (s t : K → Bool) : Prop :=
  Shows L read s [read t] t

theorem Together.same (h : Together L read s t) : read s = read t := by
  obtain ⟨r0, e⟩ := h.last
  cases r0 with
  | nil => exact (List.cons.inj e).1.symm
  | cons x r0 => simp at e

theorem Together.refl (h : L s) : Together L read s s := Shows.refl h

theorem Together.symm (h : Together L read s t) : Together L read t s := by
  have := Shows.symm h
  rw [← h.same] at this
  exact this

theorem Together.trans (h : Together L read s t) (h' : Together L read t u) :
    Together L read s u := by
  have := Shows.trans (r0 := []) h h'
  rw [h'.same] at this
  exact this

theorem together_of_play {m : Nat} (h : Play L read s 0 m t) : Together L read s t := by
  generalize e : 0 = k at h
  induction h with
  | stay h => exact .refl h
  | still _ move hu same ih =>
    have := (ih e).step move hu
    rw [same, note_same] at this
    unfold Together
    rw [same]
    exact this
  | turn => cases e

theorem play_of_together (h : Together L read s t) : ∃ m, Play L read s 0 m t := by
  have go : ∀ {l r t}, Walk L read s l r t → r.length = 1 → ∃ m, Play L read s 0 m t := by
    intro l r t w
    induction w with
    | stay h => exact fun _ => ⟨0, .stay h⟩
    | @step l r t u w move hu ih =>
      intro len
      by_cases h : read t = read u
      · rw [h, note_same] at len
        obtain ⟨m, play⟩ := ih len
        exact ⟨m + 1, .still play move hu h.symm⟩
      · obtain ⟨r0, e⟩ := w.head
        rw [note_new h, e] at len
        simp at len
  obtain ⟨l, w⟩ := h
  exact go w rfl

/-- A walk with at most one change of the reading can be added to every walk. -/
theorem Shows.note_trans {y : P} (h : Shows L read s r t)
    (h' : Shows L read t (note (read t) y [read t]) u) : Shows L read s (note (read t) y r) u := by
  by_cases e : read t = y
  · rw [e, note_same] at h' ⊢
    exact Shows.trans (r0 := []) h h'
  · rw [note_new e] at h' ⊢
    exact Shows.trans (r0 := [y]) h h'

end Walks

/-! #### Three copies of a machine and one more piece -/

/-- One of the three copies in a state of the larger machine. -/
def copy (a : Option (Fin 3 × K) → Bool) (c : Fin 3) : K → Bool := fun i => a (some (c, i))

/-- The majority of the three copies. -/
def core (a : Option (Fin 3 × K) → Bool) : K → Bool := middle (copy a 0) (copy a 1) (copy a 2)

/-- All three copies are in the state `s` and the additional piece is at `b`. -/
def lift (b : Bool) (s : K → Bool) : Option (Fin 3 × K) → Bool
  | none => b
  | some (_, i) => s i

/-- The legal states of the larger machine. Every mixture of the three copies is legal. -/
def Mixed (L : (K → Bool) → Prop) (a : Option (Fin 3 × K) → Bool) : Prop :=
  ∀ φ : K → Fin 3, L fun i => a (some (φ i, i))

/-- The three copies are states from the list `l`, and these states are equal or neighbours. -/
def Close (l : List (K → Bool)) (a : Option (Fin 3 × K) → Bool) : Prop :=
  ∃ m m', m ∈ l ∧ m' ∈ l ∧ (m' = m ∨ OneMove m m') ∧ ∀ c, copy a c = m ∨ copy a c = m'

open Classical in
/-- The reading of the larger machine. If the additional piece is on and the copies are close to the
walk with the states `l`, then it shows `g x` instead of `x`. -/
noncomputable def retold (read : (K → Bool) → P) (l : List (K → Bool)) (g : P → P)
    (a : Option (Fin 3 × K) → Bool) : P :=
  if a none = true ∧ Close l a then g (read (core a)) else read (core a)

instance [Listed K] : Listed (Option (Fin 3 × K)) where
  all := none :: (fins 3).bind fun c => Listed.all.map fun i => some (c, i)
  complete := fun z => by
    match z with
    | none => exact List.mem_cons_self _ _
    | some (c, i) =>
      exact List.mem_cons_of_mem _ (List.mem_bind.2
        ⟨c, fins_complete _ c, List.mem_map.2 ⟨i, Listed.complete i, rfl⟩⟩)

theorem other_bit {x y z : Bool} (h : x ≠ y) (h' : z ≠ y) : x = z := by
  revert h h'; cases x <;> cases y <;> cases z <;> simp

theorem maj_mix {a b c x y z : Bool} (hx : x = a ∨ x = maj a b c) (hy : y = b ∨ y = maj a b c)
    (hz : z = c ∨ z = maj a b c) : maj x y z = maj a b c := by
  rcases hx with h | h <;> rcases hy with h' | h' <;> rcases hz with h'' | h'' <;>
    rw [h, h', h''] <;> clear h h' h'' <;> cases a <;> cases b <;> cases c <;> rfl

section Tube

variable {L : (K → Bool) → Prop} {read : (K → Bool) → P} {Z : Puzzle P} {g : P → P}
  {l : List (K → Bool)} {a b : Option (Fin 3 × K) → Bool} {s t : K → Bool} {r : List P}
  {c : Fin 3} {i : K} {on : Bool}

theorem core_at {x : Bool} (h : ∀ c', c' ≠ c → copy a c' i = x) : core a i = x := by
  match c, h with
  | 0, h => exact maj_right (h 1 (by decide)) (h 2 (by decide))
  | 1, h => exact maj_outer (h 0 (by decide)) (h 2 (by decide))
  | 2, h => exact maj_left (h 0 (by decide)) (h 1 (by decide))

theorem core_is (a : Option (Fin 3 × K) → Bool) (i : K) : ∃ c, core a i = copy a c i := by
  by_cases h : copy a 1 i = copy a 0 i
  · exact ⟨0, maj_left rfl h⟩
  · by_cases h' : copy a 2 i = copy a 0 i
    · exact ⟨0, maj_outer rfl h'⟩
    · exact ⟨1, maj_right rfl (other_bit h' h)⟩

theorem core_lift (on : Bool) (s : K → Bool) : core (lift on s) = s :=
  funext fun _ => maj_left rfl rfl

theorem mixed_closed (closed : Closed L) : Closed (Mixed L) := fun _ _ _ hs ht hu φ =>
  closed _ _ _ (hs φ) (ht φ) (hu φ)

theorem mixed_lift (h : L s) : Mixed L (lift on s) := fun _ => h

theorem core_legal (closed : Closed L) (h : Mixed L a) : L (core a) :=
  closed _ _ _ (h fun _ => 0) (h fun _ => 1) (h fun _ => 2)

theorem close_lift (h : s ∈ l) : Close l (lift on s) :=
  ⟨s, s, h, h, Or.inl rfl, fun _ => Or.inl rfl⟩

/-- Close to the walk the majority is one of the two states. -/
theorem close_core (h : Close l a) : ∃ m m', m ∈ l ∧ m' ∈ l ∧ (m' = m ∨ OneMove m m') ∧
    core a = m ∧ ∀ c, copy a c = m ∨ copy a c = m' := by
  obtain ⟨m, m', hm, hm', adj, all⟩ := h
  have two : core a = m ∨ core a = m' := by
    rcases all 0 with h0 | h0 <;> rcases all 1 with h1 | h1 <;> rcases all 2 with h2 | h2
    · exact Or.inl (funext fun i => maj_left (congrFun h0 i) (congrFun h1 i))
    · exact Or.inl (funext fun i => maj_left (congrFun h0 i) (congrFun h1 i))
    · exact Or.inl (funext fun i => maj_outer (congrFun h0 i) (congrFun h2 i))
    · exact Or.inr (funext fun i => maj_right (congrFun h1 i) (congrFun h2 i))
    · exact Or.inl (funext fun i => maj_right (congrFun h1 i) (congrFun h2 i))
    · exact Or.inr (funext fun i => maj_outer (congrFun h0 i) (congrFun h2 i))
    · exact Or.inr (funext fun i => maj_left (congrFun h0 i) (congrFun h1 i))
    · exact Or.inr (funext fun i => maj_left (congrFun h0 i) (congrFun h1 i))
  rcases two with e | e
  · exact ⟨m, m', hm, hm', adj, e, all⟩
  · exact ⟨m', m, hm', hm, adj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm), e,
      fun c => (all c).symm⟩

theorem apart {c c' : Fin 3} {i j : K} (h : c' ≠ c ∨ j ≠ i) :
    (some (c', j) : Option (Fin 3 × K)) ≠ some (c, i) := fun e => by
  have e' := Option.some.inj e
  exact h.elim (fun h => h (congrArg Prod.fst e')) fun h => h (congrArg Prod.snd e')

theorem core_rest (rest : ∀ z, z ≠ some (c, i) → b z = a z) {j : K} (hj : j ≠ i) :
    core b j = core a j := by
  show maj (b (some (0, j))) (b (some (1, j))) (b (some (2, j))) = _
  rw [rest _ (apart (Or.inr hj)), rest _ (apart (Or.inr hj)), rest _ (apart (Or.inr hj))]
  rfl

/-- A move of a copied piece keeps the majority or moves one piece of it. -/
theorem core_move (rest : ∀ z, z ≠ some (c, i) → b z = a z) :
    core b = core a ∨ OneMove (core a) (core b) := by
  by_cases h : core b i = core a i
  · refine Or.inl (funext fun j => ?_)
    by_cases hj : j = i
    · rw [hj]; exact h
    · exact core_rest rest hj
  · exact Or.inr ⟨i, h, fun j hj => core_rest rest hj⟩

/-- Close to the walk, a move of a copied piece stays close or keeps the majority. -/
theorem close_move (diff : b (some (c, i)) ≠ a (some (c, i)))
    (rest : ∀ z, z ≠ some (c, i) → b z = a z) (h : Close l a) : Close l b ∨ core b = core a := by
  obtain ⟨m, m', hm, hm', adj, all⟩ := h
  by_cases e : m' i = m i
  · refine Or.inr (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      have val : ∀ c', copy a c' j = m j := fun c' =>
        (all c').elim (fun h => congrFun h j) fun h => (congrFun h j).trans e
      have val' : ∀ c', c' ≠ c → copy b c' j = m j := fun c' hc =>
        (rest _ (apart (Or.inl hc))).trans (val c')
      exact (core_at val').trans (core_at (c := c) fun c' _ => val c').symm
    · exact core_rest rest hj
  · obtain ⟨k, hk, hr⟩ := adj.resolve_left fun h => e (by rw [h])
    have ik : i = k := Classical.byContradiction fun h => e (hr i h)
    subst ik
    refine Or.inl ⟨m, m', hm, hm', adj, fun c' => ?_⟩
    by_cases hc : c' = c
    · subst hc
      rcases all c' with h | h
      · refine Or.inr (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj
          exact other_bit (fun c => diff (c.trans (congrFun h j).symm)) hk
        · exact (rest _ (apart (Or.inr hj))).trans ((congrFun h j).trans (hr j hj).symm)
      · refine Or.inl (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj
          exact other_bit (fun c => diff (c.trans (congrFun h j).symm)) (Ne.symm hk)
        · exact (rest _ (apart (Or.inr hj))).trans ((congrFun h j).trans (hr j hj))
    · rcases all c' with h | h
      · exact Or.inl (funext fun j => (rest _ (apart (Or.inl hc))).trans (congrFun h j))
      · exact Or.inr (funext fun j => (rest _ (apart (Or.inl hc))).trans (congrFun h j))

/-- The larger machine follows the puzzle, if `g` moves every position of the walk by at most one
move and keeps neighbours. -/
theorem retold_follows (undo : Z.Undoable) (closed : Closed L) (follows : Follows L read Z)
    (labels : ∀ m, m ∈ l → read m ∈ r) (g1 : ∀ x, x ∈ r → g x = x ∨ Z.move x (g x))
    (g2 : ∀ x y, x ∈ r → y ∈ r → Z.move x y → g x = g y ∨ Z.move (g x) (g y)) :
    Follows (Mixed L) (retold read l g) Z := by
  intro a b ha hb ⟨z, diff, rest⟩
  have inr : ∀ {a}, Close l a → read (core a) ∈ r := fun h => by
    obtain ⟨m, _, hm, _, _, e, _⟩ := close_core h
    rw [e]; exact labels m hm
  have up : ∀ x, x ∈ r → x = g x ∨ Z.move x (g x) := fun x hx => (g1 x hx).imp Eq.symm id
  have down : ∀ x, x ∈ r → g x = x ∨ Z.move (g x) x := fun x hx => (g1 x hx).imp id (undo _ _)
  match z, diff, rest with
  | none, diff, rest =>
    have same : ∀ c, copy b c = copy a c := fun c => funext fun i => rest _ (by simp)
    have cores : core b = core a := by unfold core; rw [same, same, same]
    have closes : Close l b ↔ Close l a := by unfold Close; simp only [same]
    unfold retold
    rw [cores]
    by_cases h : Close l a
    · by_cases ha' : a none = true
      · have hb' : ¬ b none = true := fun c => diff (c.trans ha'.symm)
        rw [if_pos ⟨ha', h⟩, if_neg fun c => hb' c.1]
        exact down _ (inr h)
      · have hb' : b none = true := by
          revert diff ha'; cases a none <;> cases b none <;> simp
        rw [if_neg fun c => ha' c.1, if_pos ⟨hb', closes.2 h⟩]
        exact up _ (inr h)
    · rw [if_neg fun c => h c.2, if_neg fun c => h (closes.1 c.2)]
      exact Or.inl rfl
  | some (c, i), diff, rest =>
    have top : b none = a none := rest _ (by simp)
    have step : read (core a) = read (core b) ∨ Z.move (read (core a)) (read (core b)) := by
      rcases core_move rest with e | e
      · rw [e]; exact Or.inl rfl
      · exact follows _ _ (core_legal closed ha) (core_legal closed hb) e
    unfold retold
    rw [top]
    by_cases on : a none = true
    · by_cases h : Close l a <;> by_cases h' : Close l b
      · rw [if_pos ⟨on, h⟩, if_pos ⟨on, h'⟩]
        rcases step with e | e
        · rw [e]; exact Or.inl rfl
        · exact g2 _ _ (inr h) (inr h') e
      · rw [if_pos ⟨on, h⟩, if_neg fun c => h' c.2,
          (close_move diff rest h).resolve_left h']
        exact down _ (inr h)
      · rw [if_neg fun c => h c.2, if_pos ⟨on, h'⟩,
          (close_move (Ne.symm diff) (fun z hz => (rest z hz).symm) h').resolve_left h]
        exact up _ (inr h')
      · rw [if_neg fun c => h c.2, if_neg fun c => h' c.2]
        exact step
    · rw [if_neg fun c => on c.1, if_neg fun c => on c.1]
      exact step

/-! Walks in the larger machine -/

/-- The three copies in three given states. -/
def trio (on : Bool) (x y z : K → Bool) : Option (Fin 3 × K) → Bool
  | none => on
  | some (c, i) => if c = 0 then x i else if c = 1 then y i else z i

theorem trio_same : trio on s s s = lift on s := funext fun z => by
  match z with
  | none => rfl
  | some (c, i) =>
    show (if c = 0 then s i else if c = 1 then s i else s i) = s i
    split
    · rfl
    · split <;> rfl

theorem trio_copy {x y z : K → Bool} (hx : x = s ∨ x = t) (hy : y = s ∨ y = t)
    (hz : z = s ∨ z = t) (c : Fin 3) :
    copy (trio on x y z) c = s ∨ copy (trio on x y z) c = t := by
  match c with
  | 0 => exact hx
  | 1 => exact hy
  | 2 => exact hz

/-- If the copies are in two neighbouring legal states, then every mixture is one of them. -/
theorem mixed_near (hs : L s) (ht : L t) (move : OneMove s t)
    (all : ∀ c, copy a c = s ∨ copy a c = t) : Mixed L a := by
  intro φ
  obtain ⟨i, _, rest⟩ := move
  rcases all (φ i) with h | h
  · have e : (fun i => a (some (φ i, i))) = s := funext fun j => by
      by_cases hj : j = i
      · subst hj; exact congrFun h j
      · exact (all (φ j)).elim (fun h => congrFun h j) fun h => (congrFun h j).trans (rest j hj)
    rw [e]; exact hs
  · have e : (fun i => a (some (φ i, i))) = t := funext fun j => by
      by_cases hj : j = i
      · subst hj; exact congrFun h j
      · exact (all (φ j)).elim (fun h => (congrFun h j).trans (rest j hj).symm)
          fun h => congrFun h j
    rw [e]; exact ht

theorem retold_eq (top : a none = b none) (e : core a = core b)
    (near : a none = true → (Close l a ↔ Close l b)) : retold read l g a = retold read l g b := by
  unfold retold
  rw [← top, e]
  by_cases on : a none = true
  · by_cases h : Close l a
    · rw [if_pos ⟨on, h⟩, if_pos ⟨on, (near on).1 h⟩]
    · rw [if_neg fun c => h c.2, if_neg fun c => h ((near on).2 c.2)]
  · rw [if_neg fun c => on c.1, if_neg fun c => on c.1]

theorem retold_on (h : s ∈ l) : retold read l g (lift true s) = g (read s) := by
  unfold retold
  rw [if_pos ⟨rfl, close_lift h⟩, core_lift]

theorem retold_off : retold read l g (lift false s) = read s := by
  unfold retold
  rw [if_neg fun c => Bool.noConfusion c.1, core_lift]

/-- One move of the small machine is followed by three moves of the larger machine. -/
theorem lift_step (hs : L s) (ht : L t) (move : OneMove s t)
    (near : on = true → s ∈ l ∧ t ∈ l) :
    Shows (Mixed L) (retold read l g) (lift on s)
      (note (retold read l g (lift on s)) (retold read l g (lift on t))
        [retold read l g (lift on s)]) (lift on t) := by
  have ss : s = s ∨ s = t := Or.inl rfl
  have tt : t = s ∨ t = t := Or.inr rfl
  have copies1 := trio_copy (on := on) tt ss ss
  have copies2 := trio_copy (on := on) tt tt ss
  have value1 : retold read l g (trio on t s s) = retold read l g (lift on s) :=
    retold_eq rfl ((funext fun _ => maj_right rfl rfl).trans (core_lift on s).symm) fun h =>
      ⟨fun _ => close_lift (near h).1, fun _ =>
        ⟨s, t, (near h).1, (near h).2, Or.inr move, copies1⟩⟩
  have value2 : retold read l g (trio on t t s) = retold read l g (lift on t) :=
    retold_eq rfl ((funext fun _ => maj_left rfl rfl).trans (core_lift on t).symm) fun h =>
      ⟨fun _ => close_lift (near h).2, fun _ =>
        ⟨s, t, (near h).1, (near h).2, Or.inr move, copies2⟩⟩
  have legal1 := mixed_near hs ht move copies1
  have legal2 := mixed_near hs ht move copies2
  have others : ∀ {x y z x' y' z' : K → Bool} {c i}, (∀ j, j ≠ i → x' j = x j ∧ y' j = y j ∧
      z' j = z j) → (c ≠ 0 → x' = x) → (c ≠ 1 → y' = y) → (c ≠ 2 → z' = z) →
      ∀ w, w ≠ some (c, i) → trio on x' y' z' w = trio on x y z w := by
    intro x y z x' y' z' c i off h0 h1 h2 w hw
    match w, hw with
    | none, _ => rfl
    | some (d, j), hw =>
      by_cases hj : j = i
      · subst hj
        have hd : d ≠ c := fun h => hw (by rw [h])
        match d, hd with
        | 0, hd => exact congrFun (h0 (Ne.symm hd)) j
        | 1, hd => exact congrFun (h1 (Ne.symm hd)) j
        | 2, hd => exact congrFun (h2 (Ne.symm hd)) j
      · match d with
        | 0 => exact (off j hj).1
        | 1 => exact (off j hj).2.1
        | 2 => exact (off j hj).2.2
  obtain ⟨i, ne, rest⟩ := move
  have move1 : OneMove (lift on s) (trio on t s s) := by
    rw [← trio_same]
    exact ⟨some (0, i), ne, others (fun j hj => ⟨rest j hj, rfl, rfl⟩) (fun h => absurd rfl h)
      (fun _ => rfl) fun _ => rfl⟩
  have move2 : OneMove (trio on t s s) (trio on t t s) :=
    ⟨some (1, i), ne, others (fun j hj => ⟨rfl, rest j hj, rfl⟩) (fun _ => rfl)
      (fun h => absurd rfl h) fun _ => rfl⟩
  have move3 : OneMove (trio on t t s) (lift on t) := by
    rw [← trio_same]
    exact ⟨some (2, i), ne, others (fun j hj => ⟨rfl, rfl, rest j hj⟩) (fun _ => rfl)
      (fun _ => rfl) fun h => absurd rfl h⟩
  have h1 := Shows.one (read := retold read l g) (mixed_lift hs) move1 legal1
  rw [value1, note_same] at h1
  have h2 := h1.step move2 legal2
  rw [value1, value2] at h2
  have h3 := h2.step move3 (mixed_lift ht)
  rw [value2, note_same] at h3
  exact h3

/-- Every walk of the small machine is a walk of the larger machine with the additional piece
off. -/
theorem walk_below (h : Shows L read s r t) :
    Shows (Mixed L) (retold read l g) (lift false s) r (lift false t) := by
  obtain ⟨l', w⟩ := h
  induction w with
  | stay h =>
    have := Shows.refl (L := Mixed L) (read := retold read l g) (mixed_lift (on := false) h)
    rw [retold_off] at this
    exact this
  | step w move hu ih =>
    have h := lift_step (read := read) (l := l) (g := g) (on := false) w.finish hu move
      fun h => Bool.noConfusion h
    have := ih.note_trans h
    rw [retold_off, retold_off] at this
    exact this

/-- The positions of a walk after every position `x` has been replaced by `g x`. -/
noncomputable def told (g : P → P) : List P → List P
  | [] => []
  | [x] => [g x]
  | x :: y :: r => note (g y) (g x) (told g (y :: r))

theorem told_note (g : P → P) (x y : P) (r : List P) :
    told g (note y x (y :: r)) = note (g y) (g x) (told g (y :: r)) := by
  by_cases h : y = x
  · rw [h, note_same, note_same]
  · rw [note_new h]; rfl

/-- With the additional piece on, a walk through states from `l` shows the new positions. -/
theorem walk_on_top {l' : List (K → Bool)} (w : Walk L read s l' r t) (sub : ∀ x, x ∈ l' → x ∈ l) :
    Shows (Mixed L) (retold read l g) (lift true s) (told g r) (lift true t) := by
  induction w with
  | stay h =>
    have := Shows.refl (L := Mixed L) (read := retold read l g) (mixed_lift (on := true) h)
    rw [retold_on (sub _ (List.mem_cons_self _ _))] at this
    exact this
  | @step l' r t u w move hu ih =>
    have tl := sub t (List.mem_cons_of_mem _ w.end_mem)
    have ul := sub u (List.mem_cons_self _ _)
    have h := lift_step (read := read) (l := l) (g := g) (on := true) w.finish hu move
      fun _ => ⟨tl, ul⟩
    have := (ih fun x hx => sub x (List.mem_cons_of_mem _ hx)).note_trans h
    obtain ⟨r0, e⟩ := w.head
    rw [retold_on tl, retold_on ul, e, ← told_note, ← e] at this
    exact this

/-- From every legal state the three copies can be brought together without a change of the
reading. -/
theorem settle [Listed K] (h : Mixed L a) (near : a none = true → Close l a) :
    Together (Mixed L) (retold read l g) a (lift (a none) (core a)) := by
  obtain ⟨_, _, play⟩ := change (L := Mixed L) (read := retold read l g) (s := a)
    (t := lift (a none) (core a)) Listed.all (fun i _ => Listed.complete i) fun f hf => by
      have bits : ∀ c i, f (some (c, i)) = a (some (c, i)) ∨ f (some (c, i)) = core a i :=
        fun c i => hf (some (c, i))
      have top : f none = a none := (hf none).elim id id
      have cores : core f = core a := funext fun i => maj_mix (bits 0 i) (bits 1 i) (bits 2 i)
      constructor
      · intro φ
        have each : ∀ i, ∃ c, f (some (φ i, i)) = a (some (c, i)) := fun i => by
          rcases bits (φ i) i with e | e
          · exact ⟨_, e⟩
          · obtain ⟨c, hc⟩ := core_is a i
            exact ⟨c, e.trans hc⟩
        obtain ⟨ψ, hψ⟩ := Classical.axiomOfChoice each
        rw [funext hψ]
        exact h ψ
      · refine retold_eq top cores fun on => ⟨fun _ => near (top.symm.trans on), fun hc => ?_⟩
        obtain ⟨m, m', hm, hm', adj, e, all⟩ := close_core hc
        refine ⟨m, m', hm, hm', adj, fun c => ?_⟩
        rcases all c with ec | ec
        · exact Or.inl (funext fun i => (bits c i).elim (fun h => h.trans (congrFun ec i))
            fun h => h.trans (congrFun e i))
        · rcases adj with same | ⟨i, _, rest⟩
          · subst same
            exact Or.inl (funext fun i => (bits c i).elim (fun h => h.trans (congrFun ec i))
              fun h => h.trans (congrFun e i))
          · rcases bits c i with h | h
            · refine Or.inr (funext fun j => ?_)
              by_cases hj : j = i
              · subst hj; exact h.trans (congrFun ec j)
              · exact (bits c j).elim (fun h => h.trans (congrFun ec j))
                  fun h => (h.trans (congrFun e j)).trans (rest j hj).symm
            · refine Or.inl (funext fun j => ?_)
              by_cases hj : j = i
              · subst hj; exact h.trans (congrFun e j)
              · exact (bits c j).elim (fun h => (h.trans (congrFun ec j)).trans (rest j hj))
                  fun h => h.trans (congrFun e j)
  exact together_of_play play

/-- Every legal state of the larger machine is joined, without a change of the reading, to a state of
the small machine with the additional piece off, or to a state of the walk with this piece on. -/
theorem covered [Listed K] (closed : Closed L) (h : Mixed L a) :
    (∃ m, L m ∧ Together (Mixed L) (retold read l g) a (lift false m)) ∨
    ∃ m, m ∈ l ∧ Together (Mixed L) (retold read l g) a (lift true m) := by
  have legal := core_legal closed h
  by_cases on : a none = true
  · by_cases near : Close l a
    · obtain ⟨m, _, hm, _, _, e, _⟩ := close_core near
      have := settle (read := read) (g := g) h fun _ => near
      rw [on, e] at this
      exact Or.inr ⟨m, hm, this⟩
    · -- First move the additional piece.
      let a' : Option (Fin 3 × K) → Bool := fun z => match z with
        | none => false
        | some p => a (some p)
      have h' : Mixed L a' := h
      have one : OneMove a a' := ⟨none, by rw [on]; exact Bool.noConfusion, fun z hz => by
        cases z with
        | none => exact absurd rfl hz
        | some p => rfl⟩
      have r1 : retold read l g a = read (core a) := if_neg fun c => near c.2
      have r2 : retold read l g a' = read (core a) := if_neg fun c => Bool.noConfusion c.1
      have s1 := Shows.one (read := retold read l g) h one h'
      rw [r1, r2, note_same, ← r2] at s1
      have s2 := settle (read := read) (l := l) (g := g) h' fun c => Bool.noConfusion c
      exact Or.inl ⟨core a, legal, Together.trans s1 s2⟩
  · have off : a none = false := by revert on; cases a none <;> simp
    have := settle (read := read) (l := l) (g := g) h fun c => absurd c on
    rw [off] at this
    exact Or.inl ⟨core a, legal, this⟩

end Tube

/-! #### Machines under construction -/

/-- Some solution leads from `p` to `q`. -/
def Linked (Z : Puzzle P) (p q : P) : Prop := ∃ r, Path Z p r q

section Links

variable {Z : Puzzle P} {p q r : P}

theorem Linked.refl (p : P) : Linked Z p p := ⟨_, .stay⟩

theorem Linked.trans (h : Linked Z p q) (h' : Linked Z q r) : Linked Z p r := by
  obtain ⟨_, w⟩ := h'
  induction w with
  | stay => exact h
  | move _ m ih => exact let ⟨_, w⟩ := ih; ⟨_, .move w m⟩

theorem Linked.symm (undo : Z.Undoable) (h : Linked Z p q) : Linked Z q p := by
  obtain ⟨_, w⟩ := h
  induction w with
  | stay => exact .refl _
  | move _ m ih => exact Linked.trans ⟨_, .move .stay (undo _ _ m)⟩ ih

end Links

/-- A machine that follows the puzzle `Z`. Its legal states are closed under majority, and two legal
states are joined by a walk whenever the puzzle has a solution between the positions that they
show. It may still fail to be a machine for `Z`, because a position can be shown in several
separate regions and moves can be missing. -/
structure Board (Z : Puzzle P) where
  K : Type
  listed : Listed K
  L : (K → Bool) → Prop
  closed : Closed L
  read : (K → Bool) → P
  follows : Follows L read Z
  conn : ∀ s t, L s → L t → Linked Z (read s) (read t) → ∃ r, Shows L read s r t
  free : (∀ p q, Linked Z p q) → ∀ s, L s

/-- The machine `B'` contains a copy of the machine `B`. -/
def Grows {Z : Puzzle P} (B B' : Board Z) (ι : (B.K → Bool) → B'.K → Bool) : Prop :=
  ∀ s r t, Shows B.L B.read s r t → Shows B'.L B'.read (ι s) r (ι t)

section Boards

variable {Z : Puzzle P} {B B' B'' : Board Z} {ι : (B.K → Bool) → B'.K → Bool}
  {κ : (B'.K → Bool) → B''.K → Bool}

theorem Grows.legal (h : Grows B B' ι) {s : B.K → Bool} (hs : B.L s) : B'.L (ι s) :=
  (h s _ s (.refl hs)).start

theorem Grows.reads (h : Grows B B' ι) {s : B.K → Bool} (hs : B.L s) :
    B'.read (ι s) = B.read s := by
  obtain ⟨r, e⟩ := (h s _ s (.refl hs)).head
  exact (List.cons.inj e).1.symm

theorem Grows.together (h : Grows B B' ι) {s t : B.K → Bool} (hs : Together B.L B.read s t) :
    Together B'.L B'.read (ι s) (ι t) := by
  have := h s _ t hs
  rw [← h.reads hs.finish] at this
  exact this

theorem Grows.trans (h : Grows B B' ι) (h' : Grows B' B'' κ) : Grows B B'' fun s => κ (ι s) :=
  fun s r t hs => h' _ r _ (h s r t hs)

theorem note_reverse (x y : P) : (note x y [x]).reverse = note y x [y] := by
  by_cases h : x = y
  · rw [h, note_same]; rfl
  · rw [note_new h, note_new (Ne.symm h)]; rfl

/-- **The main step.** Take a walk `w` from `a` to `t` in a machine and a map `g` that moves every
position of this walk by at most one move and keeps neighbours. Then there is a larger machine with a
second copy of the walk on which every position `x` is replaced by `g x`. Every state of the larger
machine is joined, without a change of the reading, to an old state or to a state of this copy. -/
theorem tube (undo : Z.Undoable) (B : Board Z) {a t : B.K → Bool} {l : List (B.K → Bool)}
    {r : List P} (w : Walk B.L B.read a l r t) (g : P → P)
    (g1 : ∀ x, x ∈ r → g x = x ∨ Z.move x (g x))
    (g2 : ∀ x y, x ∈ r → y ∈ r → Z.move x y → g x = g y ∨ Z.move (g x) (g y)) :
    ∃ (B' : Board Z) (ι top : (B.K → Bool) → B'.K → Bool), Grows B B' ι ∧
      (∀ m, m ∈ l → Shows B'.L B'.read (ι m) (note (B.read m) (g (B.read m)) [B.read m]) (top m)) ∧
      (∀ m l' r', Walk B.L B.read a l' r' m → (∀ x, x ∈ l' → x ∈ l) →
        Shows B'.L B'.read (top a) (told g r') (top m)) ∧
      ∀ s, B'.L s → (∃ m, B.L m ∧ Together B'.L B'.read s (ι m)) ∨
        ∃ m, m ∈ l ∧ Together B'.L B'.read s (top m) := by
  letI := B.listed
  have follows := retold_follows undo B.closed B.follows (fun m hm => (w.part m hm).2.1) g1 g2
  have up : ∀ m, m ∈ l → Shows (Mixed B.L) (retold B.read l g) (lift false m)
      (note (B.read m) (g (B.read m)) [B.read m]) (lift true m) := by
    intro m hm
    have legal := (w.part m hm).1
    have one : OneMove (lift false m) (lift true m) := ⟨none, Bool.noConfusion, fun z hz => by
      cases z with
      | none => exact absurd rfl hz
      | some p => rfl⟩
    have := Shows.one (read := retold B.read l g) (mixed_lift legal) one (mixed_lift legal)
    rw [retold_off, retold_on hm] at this
    exact this
  have down : ∀ s, Mixed B.L s → ∃ m, B.L m ∧ ∃ r, Shows (Mixed B.L) (retold B.read l g) s r
      (lift false m) := by
    intro s hs
    rcases covered (read := B.read) (l := l) (g := g) B.closed hs with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · exact ⟨m, hm, _, h⟩
    · obtain ⟨_, _, all⟩ := (up m hm).symm.after
      exact ⟨m, (w.part m hm).1, _, all _ _ h⟩
  refine ⟨⟨Option (Fin 3 × B.K), inferInstance, Mixed B.L, mixed_closed B.closed,
    retold B.read l g, follows, ?_, fun all _ _ => B.free all _⟩, lift false, lift true, fun s r t h => walk_below h, up,
    fun m l' r' w' sub => walk_on_top w' sub, fun s hs => covered B.closed hs⟩
  intro s u hs hu link
  obtain ⟨m, hm, _, h⟩ := down s hs
  obtain ⟨n, hn, _, h'⟩ := down u hu
  have p1 := h.path follows
  have p2 := h'.path follows
  rw [retold_off] at p1 p2
  obtain ⟨_, h2⟩ := B.conn m n hm hn
    (Linked.trans (Linked.symm undo ⟨_, p1⟩) (link.trans ⟨_, p2⟩))
  obtain ⟨_, _, all⟩ := (walk_below (l := l) (g := g) h2).after
  obtain ⟨_, _, all'⟩ := h'.symm.after
  exact ⟨_, all' _ _ (all _ _ h)⟩

/-- In every machine a walk that shows `r` can be replaced, after the machine has been enlarged, by a
walk that shows `r'`. -/
def Turns (Z : Puzzle P) (r r' : List P) : Prop := ∀ (B : Board Z) (s t : B.K → Bool),
  Shows B.L B.read s r t → ∃ (B' : Board Z) (ι : (B.K → Bool) → B'.K → Bool), Grows B B' ι ∧
    Shows B'.L B'.read (ι s) r' (ι t)

theorem Turns.refl (r : List P) : Turns Z r r := fun B _ _ h => ⟨B, id, fun _ _ _ => id, h⟩

theorem Turns.trans {r r' r'' : List P} (h : Turns Z r r') (h' : Turns Z r' r'') : Turns Z r r'' := by
  intro B s t hs
  obtain ⟨B1, i1, g1, h1⟩ := h B s t hs
  obtain ⟨B2, i2, g2, h2⟩ := h' B1 _ _ h1
  exact ⟨B2, _, g1.trans g2, h2⟩

/-- A replacement at the end of a solution. -/
theorem Turns.more {r1 r2 : List P} {p : P} (h : Turns Z (r1 ++ [p]) (r2 ++ [p])) (l : List P) :
    Turns Z (r1 ++ p :: l) (r2 ++ p :: l) := by
  intro B s t hs
  obtain ⟨a, h1, h2⟩ := hs.cut
  obtain ⟨B', i, grow, h3⟩ := h B a t h2
  exact ⟨B', i, grow, (grow _ _ _ h1).trans h3⟩

/-- A replacement that is followed by one more move. -/
theorem Turns.cons {x p : P} {l m : List P} (h : Turns Z (x :: l) m) :
    Turns Z (p :: x :: l) (p :: m) := by
  intro B s t hs
  obtain ⟨a, h1, h2⟩ := Shows.cut (r1 := [p]) hs
  obtain ⟨B', i, grow, h3⟩ := h B s a h1
  exact ⟨B', i, grow, h3.trans (grow _ _ _ h2)⟩

/-- The main step as a replacement of one solution by another. -/
theorem Turns.tube (undo : Z.Undoable) {r : List P} (g : P → P)
    (g1 : ∀ x, x ∈ r → g x = x ∨ Z.move x (g x))
    (g2 : ∀ x y, x ∈ r → y ∈ r → Z.move x y → g x = g y ∨ Z.move (g x) (g y))
    {x y : P} {r1 r2 : List P} (first : r = r1 ++ [x]) (last : r = y :: r2) {r' : List P}
    (whole : ∀ (B : Board Z) (a b c d : B.K → Bool), Shows B.L B.read a (note x (g x) [x]) b →
      Shows B.L B.read b (told g r) c → Shows B.L B.read c (note (g y) y [g y]) d →
      Shows B.L B.read a r' d) : Turns Z r r' := by
  intro B s t ⟨l, w⟩
  obtain ⟨B', ι, top, grow, up, tops, _⟩ := PuzzleLimits.tube undo B w g g1 g2
  have hx : B.read s = x := by
    obtain ⟨r0, e⟩ := Shows.last ⟨l, w⟩
    exact (List.cons.inj (List.append_inj' (e.symm.trans first) rfl).2).1
  have hy : B.read t = y := by
    obtain ⟨r0, e⟩ := w.head
    exact (List.cons.inj (e.symm.trans last)).1
  have sl : s ∈ l := by
    have : ∀ {l r t}, Walk B.L B.read s l r t → s ∈ l := fun w => by
      induction w with
      | stay => exact List.mem_cons_self _ _
      | step _ _ _ ih => exact List.mem_cons_of_mem _ ih
    exact this w
  have h1 := up s sl
  have h2 := tops t l r w fun _ => id
  have h3 := (up t w.end_mem).symm
  rw [note_reverse] at h3
  rw [hx] at h1
  rw [hy] at h3
  exact ⟨B', ι, grow, whole B' _ _ _ _ h1 h2 h3⟩

/-- A move there and back can be left out. -/
theorem Turns.back (undo : Z.Undoable) {p q : P} (pq : Z.move p q) : Turns Z [p, q, p] [p] := by
  refine Turns.tube undo (fun _ => p) ?_ (fun _ _ _ _ _ => Or.inl rfl) (x := p) (y := p)
    (r1 := [p, q]) (r2 := [q, p]) rfl rfl ?_
  · intro x hx
    have hx : x = p ∨ x = q ∨ x = p := by simpa using hx
    rcases hx with e | e | e
    · exact Or.inl e.symm
    · rw [e]; exact Or.inr (undo _ _ pq)
    · exact Or.inl e.symm
  · intro B a b c d h1 h2 h3
    simp only [told, note_same] at h1 h2 h3
    exact Shows.trans (r0 := []) (Shows.trans (r0 := []) h1 h2) h3

/-- A move there and back can be added. -/
theorem Turns.forth (undo : Z.Undoable) {p q : P} (pq : Z.move p q) : Turns Z [p] [p, q, p] := by
  have ne : p ≠ q := fun h => Z.changes _ (h ▸ pq)
  refine Turns.tube undo (fun _ => q) ?_ (fun _ _ _ _ _ => Or.inl rfl) (x := p) (y := p)
    (r1 := []) (r2 := []) rfl rfl ?_
  · intro x hx
    have hx : x = p := by simpa using hx
    rw [hx]
    exact Or.inr pq
  · intro B a b c d h1 h2 h3
    simp only [told, note_new ne, note_new (Ne.symm ne)] at h1 h2 h3
    exact Shows.trans (r0 := [p]) (Shows.trans (r0 := []) h1 h2) h3

/-- Every map on three different positions is given by some function. -/
theorem three_values {p q r : P} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (x y z : P) :
    ∃ g : P → P, g p = x ∧ g q = y ∧ g r = z := by
  open Classical in
  exact ⟨fun w => if w = p then x else if w = q then y else z, if_pos rfl,
    by show (if q = p then x else if q = q then y else z) = y
       rw [if_neg (Ne.symm pq), if_pos rfl],
    by show (if r = p then x else if r = q then y else z) = z
       rw [if_neg (Ne.symm pr), if_neg (Ne.symm qr)]⟩

/-- Two sides of a triangle can be replaced by the third side. -/
theorem Turns.shorten (undo : Z.Undoable) {p q r : P} (pq : Z.move p q) (qr : Z.move q r)
    (pr : Z.move p r) : Turns Z [r, q, p] [r, p] := by
  have ne : ∀ {x y : P}, Z.move x y → x ≠ y := fun h e => Z.changes _ (e ▸ h)
  obtain ⟨g, gp, gq, gr⟩ := three_values (ne pq) (ne pr) (ne qr) p p r
  have at_ : ∀ x, x ∈ [r, q, p] → x = r ∨ x = q ∨ x = p := fun x hx => by simpa using hx
  refine Turns.tube undo g ?_ ?_ (x := p) (y := r) (r1 := [r, q]) (r2 := [q, p]) rfl rfl ?_
  · intro x hx
    rcases at_ x hx with e | e | e <;> subst e
    · exact Or.inl gr
    · rw [gq]; exact Or.inr (undo _ _ pq)
    · exact Or.inl gp
  · intro x y hx hy _
    rcases at_ x hx with e | e | e <;> rcases at_ y hy with e' | e' | e' <;> rw [e, e'] <;>
      simp only [gp, gq, gr] <;> first | exact Or.inl trivial | exact Or.inr pr | exact Or.inr (undo _ _ pr)
  · intro B a b c d h1 h2 h3
    simp only [told, gp, gq, gr, note_same, note_new (ne pr)] at h1 h2 h3
    exact Shows.trans (r0 := []) (Shows.trans (r0 := [r]) h1 h2) h3

/-- One side of a triangle can be replaced by the two other sides. -/
theorem Turns.lengthen (undo : Z.Undoable) {p q r : P} (pq : Z.move p q) (qr : Z.move q r)
    (pr : Z.move p r) : Turns Z [r, p] [r, q, p] := by
  have ne : ∀ {x y : P}, Z.move x y → x ≠ y := fun h e => Z.changes _ (e ▸ h)
  obtain ⟨g, gp, _, gr⟩ := three_values (ne pq) (ne pr) (ne qr) q q r
  have at_ : ∀ x, x ∈ [r, p] → x = r ∨ x = p := fun x hx => by simpa using hx
  refine Turns.tube undo g ?_ ?_ (x := p) (y := r) (r1 := [r]) (r2 := [p]) rfl rfl ?_
  · intro x hx
    rcases at_ x hx with e | e <;> subst e
    · exact Or.inl gr
    · rw [gp]; exact Or.inr pq
  · intro x y hx hy _
    rcases at_ x hx with e | e <;> rcases at_ y hy with e' | e' <;> rw [e, e'] <;>
      simp only [gp, gr] <;> first | exact Or.inl trivial | exact Or.inr qr | exact Or.inr (undo _ _ qr)
  · intro B a b c d h1 h2 h3
    simp only [told, gp, gr, note_same, note_new (ne pq), note_new (ne qr)] at h1 h2 h3
    exact Shows.trans (r0 := []) (Shows.trans (r0 := [r]) h1 h2) h3

/-- Two sides of a square can be replaced by the two other sides. -/
theorem Turns.square (undo : Z.Undoable) {p q q' r : P} (pq : Z.move p q) (qr : Z.move q r)
    (pq' : Z.move p q') (qr' : Z.move q' r) : Turns Z [r, q, p] [r, q', p] := by
  have ne : ∀ {x y : P}, Z.move x y → x ≠ y := fun h e => Z.changes _ (e ▸ h)
  by_cases pr : p = r
  · subst pr
    exact (Turns.back undo pq).trans (Turns.forth undo pq')
  obtain ⟨g, gp, gq, gr⟩ := three_values (ne pq) pr (ne qr) q' r r
  have at_ : ∀ x, x ∈ [r, q, p] → x = r ∨ x = q ∨ x = p := fun x hx => by simpa using hx
  refine Turns.tube undo g ?_ ?_ (x := p) (y := r) (r1 := [r, q]) (r2 := [q, p]) rfl rfl ?_
  · intro x hx
    rcases at_ x hx with e | e | e <;> subst e
    · exact Or.inl gr
    · rw [gq]; exact Or.inr qr
    · rw [gp]; exact Or.inr pq'
  · intro x y hx hy _
    rcases at_ x hx with e | e | e <;> rcases at_ y hy with e' | e' | e' <;> rw [e, e'] <;>
      simp only [gp, gq, gr] <;>
      first | exact Or.inl trivial | exact Or.inr qr' | exact Or.inr (undo _ _ qr')
  · intro B a b c d h1 h2 h3
    simp only [told, gp, gq, gr, note_same, note_new (ne pq'), note_new (ne qr')] at h1 h2 h3
    exact Shows.trans (r0 := []) (Shows.trans (r0 := [r]) h1 h2) h3

theorem Alike.both_nil {l m : List P} (h : Alike Z l m) : l = [] ↔ m = [] := by
  induction h with
  | refl => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons => exact ⟨fun h => List.noConfusion h, fun h => List.noConfusion h⟩
  | back => exact ⟨fun h => List.noConfusion h, fun h => List.noConfusion h⟩
  | triangle => exact ⟨fun h => List.noConfusion h, fun h => List.noConfusion h⟩
  | square => exact ⟨fun h => List.noConfusion h, fun h => List.noConfusion h⟩

/-- Every small change of a solution can be carried out in an enlarged machine. -/
theorem Alike.turns (undo : Z.Undoable) {l m : List P} (h : Alike Z l m) :
    Turns Z l m ∧ Turns Z m l := by
  induction h with
  | refl => exact ⟨.refl _, .refl _⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩
  | @cons p l m h ih =>
    cases l with
    | nil =>
      have := h.both_nil.1 rfl
      subst this
      exact ⟨.refl _, .refl _⟩
    | cons x l =>
      cases m with
      | nil => cases h.both_nil.2 rfl
      | cons y m => exact ⟨ih.1.cons, ih.2.cons⟩
  | @back p q l pq _ =>
    exact ⟨Turns.more (r1 := [p, q]) (r2 := []) (Turns.back undo pq) l,
      Turns.more (r1 := []) (r2 := [p, q]) (Turns.forth undo pq) l⟩
  | @triangle p q r l pq qr pr =>
    exact ⟨Turns.more (r1 := [r, q]) (r2 := [r]) (Turns.shorten undo pq qr pr) l,
      Turns.more (r1 := [r]) (r2 := [r, q]) (Turns.lengthen undo pq qr pr) l⟩
  | @square p q q' r l pq qr pq' qr' =>
    exact ⟨Turns.more (r1 := [r, q]) (r2 := [r, q']) (Turns.square undo pq qr pq' qr') l,
      Turns.more (r1 := [r, q']) (r2 := [r, q]) (Turns.square undo pq' qr' pq qr) l⟩

end Boards

/-! #### The first machine -/

section First

variable {Z : Puzzle P} {p q : P}

open Classical in
/-- One position for every class of linked positions. -/
noncomputable def chief (Z : Puzzle P) (p : P) : P := @Classical.epsilon P ⟨p⟩ (Linked Z p)

theorem chief_linked (Z : Puzzle P) (p : P) : Linked Z p (chief Z p) :=
  @Classical.epsilon_spec P (Linked Z p) ⟨p, .refl p⟩

theorem chief_eq (undo : Z.Undoable) (h : Linked Z p q) : chief Z p = chief Z q := by
  have e : Linked Z p = Linked Z q := funext fun x =>
    propext ⟨fun hx => (h.symm undo).trans hx, fun hx => h.trans hx⟩
  unfold chief
  rw [e]

open Classical in
/-- Two equal pieces for every position. They are on for the position `x`, and only for this one. For
the position `o` all pieces are off. -/
noncomputable def code (o x : P) : P × Bool → Bool := fun z => decide (z.1 = x ∧ x ≠ o)

theorem code_inj {o x y : P} (h : code o x = code o y) : x = y := by
  have at_ : ∀ z : P, (z = x ∧ x ≠ o) ↔ (z = y ∧ y ≠ o) := fun z =>
    decide_eq_decide.1 (congrFun h (z, true))
  by_cases hx : x = o
  · by_cases hy : y = o
    · rw [hx, hy]
    · exact ((at_ y).2 ⟨rfl, hy⟩).1.symm
  · exact ((at_ x).1 ⟨rfl, hx⟩).1

instance : Listed Bool := ⟨[false, true], fun b => by cases b <;> simp⟩

instance {α β : Type} [Listed α] [Listed β] : Listed (α × β) where
  all := Listed.all.bind fun a => Listed.all.map fun b => (a, b)
  complete := fun ⟨a, b⟩ => List.mem_bind.2
    ⟨a, Listed.complete a, List.mem_map.2 ⟨b, Listed.complete b, rfl⟩⟩

open Classical in
/-- A machine with one isolated legal state for every class of linked positions. -/
theorem first_board [Listed P] (undo : Z.Undoable) (start : P) :
    ∃ B : Board Z, ∀ p, ∃ s, B.L s ∧ B.read s = chief Z p := by
  by_cases all : ∀ p q, Linked Z p q
  · refine ⟨⟨Empty, ⟨[], fun e => e.elim⟩, fun _ => True, fun _ _ _ _ _ _ => trivial,
      fun _ => chief Z start, fun _ _ _ _ _ => Or.inl rfl, fun s t _ _ _ => ?_, fun _ _ => trivial⟩,
      fun p => ⟨fun e => e.elim, trivial, chief_eq undo (all start p)⟩⟩
    have e : s = t := funext fun e => e.elim
    subst e
    exact ⟨_, .refl trivial⟩
  have twice : ∀ p, chief Z (chief Z p) = chief Z p := fun p =>
    (chief_eq undo (chief_linked Z p)).symm
  obtain ⟨o, ho⟩ : ∃ o, chief Z o = o := ⟨chief Z start, twice start⟩
  let L : (P × Bool → Bool) → Prop := fun s => ∃ x, chief Z x = x ∧ s = code o x
  have reads : ∀ s, ∃ x, L s → chief Z x = x ∧ s = code o x := fun s => by
    by_cases h : L s
    · exact let ⟨x, hx⟩ := h; ⟨x, fun _ => hx⟩
    · exact ⟨start, fun c => absurd c h⟩
  obtain ⟨read, hread⟩ := Classical.axiomOfChoice reads
  have value : ∀ x, chief Z x = x → L (code o x) ∧ read (code o x) = x := fun x hx =>
    ⟨⟨x, hx, rfl⟩, (code_inj (hread _ ⟨x, hx, rfl⟩).2).symm⟩
  have closed : Closed L := by
    intro s t u ⟨x, hx, es⟩ ⟨y, hy, et⟩ ⟨z, hz, eu⟩
    by_cases xy : x = y
    · subst xy
      exact ⟨x, hx, by rw [es, et]; exact middle_same _ _⟩
    by_cases yz : y = z
    · subst yz
      exact ⟨y, hy, by rw [et, eu]; exact middle_end _ _⟩
    by_cases xz : x = z
    · subst xz
      exact ⟨x, hx, by rw [es, eu]; exact funext fun _ => maj_outer rfl rfl⟩
    refine ⟨o, ho, funext fun w => ?_⟩
    rw [es, et, eu]
    have zero : ∀ x, w.1 ≠ x → code o x w = false := fun x h => decide_eq_false fun c => h c.1
    have none : code o o w = false := decide_eq_false fun c => c.2 rfl
    rw [none]
    by_cases wx : w.1 = x
    · exact maj_right (zero y fun h => xy (wx.symm.trans h)) (zero z fun h => xz (wx.symm.trans h))
    · by_cases wy : w.1 = y
      · exact maj_outer (zero x wx) (zero z fun h => yz (wy.symm.trans h))
      · exact maj_left (zero x wx) (zero y wy)
  have alone : ∀ s t, L s → L t → ¬ OneMove s t := by
    intro s t ⟨x, _, es⟩ ⟨y, _, et⟩ ⟨⟨w, b⟩, ne, rest⟩
    subst es; subst et
    exact ne (rest (w, !b) fun h => by cases b <;> simp at h)
  refine ⟨⟨P × Bool, inferInstance, L, closed, read, fun s t hs ht move =>
    absurd move (alone s t hs ht), ?_, fun h => absurd h all⟩, fun p => ⟨code o (chief Z p), value _ (twice p)⟩⟩
  intro s t hs ht link
  have h1 := hread s hs
  have h2 := hread t ht
  have e : read s = read t := by rw [← h1.1, ← h2.1]; exact chief_eq undo link
  have st : s = t := by rw [h1.2, h2.2, e]
  subst st
  exact ⟨_, .refl hs⟩

/-- A machine in which every position can be shown. -/
theorem board_with_positions [Listed P] (undo : Z.Undoable) (start : P) : ∀ q : List P,
    ∃ B : Board Z, (∀ p, ∃ s, B.L s ∧ B.read s = chief Z p) ∧
      ∀ p, p ∈ q → ∃ s, B.L s ∧ B.read s = p
  | [] => by
    obtain ⟨B, h⟩ := first_board undo start
    exact ⟨B, h, fun p hp => absurd hp (List.not_mem_nil _)⟩
  | p :: q => by
    obtain ⟨B, chiefs, old⟩ := board_with_positions undo start q
    -- Walk from the chief of `p` to `p` and add one position after the other.
    have go : ∀ {x r y}, Path Z x r y → (∃ s, B.L s ∧ B.read s = x) →
        ∃ (B' : Board Z) (ι : (B.K → Bool) → B'.K → Bool), Grows B B' ι ∧
          ∃ s, B'.L s ∧ B'.read s = y := by
      intro x r y path hx
      induction path with
      | stay => exact ⟨B, id, fun _ _ _ => id, hx⟩
      | @move _ y z _ yz ih =>
        obtain ⟨B1, i1, g1, s, hs, es⟩ := ih
        have h := Shows.refl (read := B1.read) hs
        rw [es] at h
        obtain ⟨B2, i2, g2, h2⟩ := Turns.forth undo yz B1 s s h
        obtain ⟨a, h3, _⟩ := Shows.cut (r1 := [y]) h2
        obtain ⟨_, e⟩ := h3.head
        exact ⟨B2, _, g1.trans g2, a, h3.finish, (List.cons.inj e).1.symm⟩
    obtain ⟨_, path⟩ := (chief_linked Z p).symm undo
    obtain ⟨B', ι, grow, new⟩ := go path (chiefs p)
    have keep : ∀ x, (∃ s, B.L s ∧ B.read s = x) → ∃ s, B'.L s ∧ B'.read s = x :=
      fun x ⟨s, hs, e⟩ => ⟨ι s, grow.legal hs, (grow.reads hs).trans e⟩
    refine ⟨B', fun p => keep _ (chiefs p), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with e | e
    · rw [e]; exact new
    · exact keep x (old x e)

/-- A machine with one chosen state for every position, in which the chosen states of two
neighbouring positions are joined by a walk that changes the reading only once. -/
theorem board_with_moves [Listed P] (undo : Z.Undoable) (start : P)
    (shrink : ∀ p r, Path Z p r p → Alike Z r [p]) : ∀ q : List (P × P),
    ∃ (B : Board Z) (c : P → B.K → Bool), (∀ p, B.L (c p) ∧ B.read (c p) = p) ∧
      ∀ e, e ∈ q → Z.move e.1 e.2 → Shows B.L B.read (c e.1) [e.2, e.1] (c e.2)
  | [] => by
    obtain ⟨B, _, h⟩ := board_with_positions undo start Listed.all
    obtain ⟨c, hc⟩ := Classical.axiomOfChoice fun p => h p (Listed.complete p)
    exact ⟨B, c, hc, fun e he => absurd he (List.not_mem_nil _)⟩
  | (x, y) :: q => by
    obtain ⟨B, c, good, old⟩ := board_with_moves undo start shrink q
    by_cases xy : Z.move x y
    · have link : Linked Z (B.read (c x)) (B.read (c y)) := by
        rw [(good x).2, (good y).2]
        exact ⟨_, .move .stay xy⟩
      obtain ⟨r, h⟩ := B.conn _ _ (good x).1 (good y).1 link
      have path := h.path B.follows
      obtain ⟨r0, e⟩ := h.head
      rw [(good x).2, (good y).2] at path
      rw [(good y).2] at e
      -- The closed solution shrinks, so the walk can be replaced by a single move.
      have a1 := Alike.cons y (shrink x _ (.move path (undo _ _ xy)))
      have a2 := Alike.back r0 (undo _ _ xy) xy
      rw [← e] at a2
      obtain ⟨B', ι, grow, h'⟩ := ((a2.symm.trans a1).turns undo).1 B _ _ h
      refine ⟨B', fun p => ι (c p), fun p => ⟨grow.legal (good p).1,
        (grow.reads (good p).1).trans (good p).2⟩, fun e he move => ?_⟩
      rcases List.mem_cons.1 he with h | h
      · rw [h]; exact h'
      · exact grow _ _ _ (old e h move)
    · refine ⟨B, c, good, fun e he move => ?_⟩
      rcases List.mem_cons.1 he with h | h
      · rw [h] at move; exact absurd move xy
      · exact old e h move

end First

/-! #### Joining separate regions -/

/-- Every state of the larger machine is joined, without a change of the reading, to a state that
comes from the smaller machine. So no new regions have appeared. -/
def Full {Z : Puzzle P} (B B' : Board Z) (ι : (B.K → Bool) → B'.K → Bool) : Prop :=
  ∀ s, B'.L s → ∃ m, B.L m ∧ Together B'.L B'.read s (ι m)

section Regions

variable {Z : Puzzle P}

theorem Full.trans {B B' B'' : Board Z} {ι : (B.K → Bool) → B'.K → Bool}
    {κ : (B'.K → Bool) → B''.K → Bool} (h : Full B B' ι) (h' : Full B' B'' κ)
    (grow : Grows B' B'' κ) : Full B B'' fun s => κ (ι s) := by
  intro s hs
  obtain ⟨m, hm, h1⟩ := h' s hs
  obtain ⟨n, hn, h2⟩ := h m hm
  exact ⟨n, hn, h1.trans (grow.together h2)⟩

theorem told_const (y : P) : ∀ {r : List P}, r ≠ [] → told (fun _ => y) r = [y]
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: z :: r, _ => by
    show note y y (told _ (z :: r)) = [y]
    rw [note_same, told_const y (r := z :: r) (fun h => List.noConfusion h)]

/-- Every position `p` has a chosen state `c p`, and neighbouring positions have chosen states that
are joined by a walk with one change of the reading. Then the region of the last state of a walk can be
joined to the region of the chosen state, if this holds for the first state. No new regions appear. -/
theorem join_walk (undo : Z.Undoable) (B : Board Z) (c : P → B.K → Bool)
    (edges : ∀ x y, Z.move x y → Shows B.L B.read (c x) [y, x] (c y)) {s t : B.K → Bool}
    {l : List (B.K → Bool)} {r : List P} (w : Walk B.L B.read s l r t)
    (hs : Together B.L B.read (c (B.read s)) s) :
    ∃ (B' : Board Z) (ι : (B.K → Bool) → B'.K → Bool), Grows B B' ι ∧ Full B B' ι ∧
      Together B'.L B'.read (ι (c (B.read t))) (ι t) := by
  induction w with
  | stay _ => exact ⟨B, id, fun _ _ _ => id, fun s hs => ⟨s, hs, .refl hs⟩, hs⟩
  | @step _ r t u w move hu ih =>
    obtain ⟨B1, i1, g1, f1, j1⟩ := ih
    have one := Shows.one (read := B.read) w.finish move hu
    by_cases same : B.read t = B.read u
    · rw [same, note_same] at one
      have := g1.together one
      exact ⟨B1, i1, g1, f1, by rw [← same]; exact j1.trans this⟩
    · have xy := (B.follows t u w.finish hu move).resolve_left same
      rw [note_new same] at one
      -- Walk from the chosen state for the new position back to the walk and then to its end.
      have e1 := g1 _ _ _ (edges _ _ (undo _ _ xy))
      have e2 : Shows B1.L B1.read (i1 (c (B.read t))) [B.read t] (i1 t) := by
        have := j1
        unfold Together at this
        rw [g1.reads w.finish] at this
        exact this
      have e3 := g1 _ _ _ one
      obtain ⟨l1, w1⟩ := (e1.trans (r0 := []) e2).trans (r0 := [B.read u]) e3
      have into : ∀ z, z ∈ [B.read u] ++ ([] ++ [B.read t, B.read u]) →
          z = B.read u ∨ z = B.read t ∨ z = B.read u := fun z hz => by simpa using hz
      obtain ⟨B2, i2, top, g2, up, tops, cov⟩ := tube undo B1 w1 (fun _ => B.read u) (fun z hz => by
        rcases into z hz with e | e | e
        · exact Or.inl e.symm
        · rw [e]; exact Or.inr xy
        · exact Or.inl e.symm) fun _ _ _ _ _ => Or.inl rfl
      have cu : B1.read (i1 (c (B.read u))) = B.read u := by
        obtain ⟨_, e⟩ := Shows.last ⟨l1, w1⟩
        have := (List.append_inj' (s₁ := [B.read u, B.read t]) e rfl).2
        exact (List.cons.inj this).1.symm
      have mem : i1 (c (B.read u)) ∈ l1 := by
        have : ∀ {s l r t}, Walk B1.L B1.read s l r t → s ∈ l := fun w => by
          induction w with
          | stay => exact List.mem_cons_self _ _
          | step _ _ _ ih => exact List.mem_cons_of_mem _ ih
        exact this w1
      have low : Shows B2.L B2.read (i2 (i1 (c (B.read u)))) [B.read u] (top (i1 (c (B.read u)))) := by
        have := up _ mem
        rw [cu, note_same] at this
        exact this
      -- The whole copy of the walk now shows the new position.
      have all : ∀ m, m ∈ l1 →
          Together B2.L B2.read (i2 (i1 (c (B.read u)))) (top m) := by
        intro m hm
        obtain ⟨_, _, l2, r2, w2, sub, _⟩ := w1.part m hm
        have h := tops m l2 r2 w2 sub
        rw [told_const _ (by obtain ⟨_, e⟩ := w2.head; rw [e]; exact List.noConfusion)] at h
        have h' := low.trans (r0 := []) h
        obtain ⟨_, e⟩ := h'.head
        have e' : B.read u = B2.read (top m) := (List.cons.inj e).1
        unfold Together
        rw [← e']
        exact h'
      refine ⟨B2, _, g1.trans g2, f1.trans (fun s hs => ?_) g2, ?_⟩
      · rcases cov s hs with h | ⟨m, hm, h⟩
        · exact h
        · exact ⟨_, (w1.part _ mem).1, h.trans (all m hm).symm⟩
      · have h := up _ w1.end_mem
        rw [g1.reads hu, note_same] at h
        have h' : Together B2.L B2.read (i2 (i1 u)) (top (i1 u)) := by
          obtain ⟨_, e⟩ := h.head
          have e' : B.read u = B2.read (top (i1 u)) := (List.cons.inj e).1
          unfold Together
          rw [← e']
          exact h
        exact (all _ w1.end_mem).trans h'.symm

/-- The regions of finitely many states can be joined to the regions of the chosen states. -/
theorem join_list (undo : Z.Undoable) (B : Board Z) (c : P → B.K → Bool)
    (good : ∀ p, B.L (c p) ∧ B.read (c p) = p)
    (edges : ∀ x y, Z.move x y → Shows B.L B.read (c x) [y, x] (c y)) :
    ∀ q : List (B.K → Bool), ∃ (B' : Board Z) (ι : (B.K → Bool) → B'.K → Bool), Grows B B' ι ∧
      Full B B' ι ∧ ∀ s, s ∈ q → B.L s → Together B'.L B'.read (ι (c (B.read s))) (ι s)
  | [] => ⟨B, id, fun _ _ _ => id, fun s hs => ⟨s, hs, .refl hs⟩,
      fun s hs => absurd hs (List.not_mem_nil _)⟩
  | s :: q => by
    obtain ⟨B1, i1, g1, f1, j1⟩ := join_list undo B c good edges q
    by_cases hs : B.L s
    · obtain ⟨r, h⟩ := B.conn (c (B.read s)) s (good _).1 hs (by rw [(good _).2]; exact .refl _)
      obtain ⟨l, w⟩ := g1 _ _ _ h
      have first : B1.read (i1 (c (B.read s))) = B.read s :=
        (g1.reads (good _).1).trans (good _).2
      obtain ⟨B2, i2, g2, f2, j2⟩ := join_walk undo B1 (fun p => i1 (c p))
        (fun x y xy => g1 _ _ _ (edges x y xy)) w (by
          rw [first]; exact .refl (g1.legal (good _).1))
      refine ⟨B2, _, g1.trans g2, f1.trans f2 g2, fun t ht legal => ?_⟩
      rcases List.mem_cons.1 ht with e | e
      · subst e
        rw [g1.reads legal] at j2
        exact j2
      · exact g2.together (j1 t e legal)
    · refine ⟨B1, i1, g1, f1, fun t ht legal => ?_⟩
      rcases List.mem_cons.1 ht with e | e
      · subst e; exact absurd legal hs
      · exact j1 t e legal

end Regions

/-! #### The theorem -/

open Classical in
/-- All maps between two finite types can be listed. -/
theorem all_maps {α β : Type} [Listed α] [Listed β] : ∃ q : List (α → β), ∀ f, f ∈ q := by
  by_cases any : ∃ _ : α → β, True
  · obtain ⟨f0, _⟩ := any
    have go : ∀ l : List α, ∃ q : List (α → β), ∀ f : α → β, ∃ g, g ∈ q ∧ ∀ i, i ∈ l → g i = f i := by
      intro l
      induction l with
      | nil => exact ⟨[f0], fun _ => ⟨f0, List.mem_cons_self _ _, fun i hi =>
          absurd hi (List.not_mem_nil _)⟩⟩
      | cons i l ih =>
        obtain ⟨q, hq⟩ := ih
        refine ⟨q.bind fun g => Listed.all.map fun b j => if j = i then b else g j, fun f => ?_⟩
        obtain ⟨g, hg, same⟩ := hq f
        refine ⟨_, List.mem_bind.2 ⟨g, hg, List.mem_map.2 ⟨f i, Listed.complete _, rfl⟩⟩, ?_⟩
        intro j hj
        show (if j = i then f i else g j) = f j
        by_cases ji : j = i
        · rw [if_pos ji, ji]
        · rw [if_neg ji]
          exact same j ((List.mem_cons.1 hj).resolve_left ji)
    obtain ⟨q, hq⟩ := go Listed.all
    refine ⟨q, fun f => ?_⟩
    obtain ⟨g, hg, same⟩ := hq f
    have e : g = f := funext fun i => same i (Listed.complete i)
    rw [← e]
    exact hg
  · exact ⟨[], fun f => absurd ⟨f, trivial⟩ any⟩

/-- Finitely many numbers have a common bound. -/
theorem common_bound {α : Type} (R : α → Nat → Prop) : ∀ q : List α,
    ∃ d, ∀ x, x ∈ q → (∃ m, R x m) → ∃ m, m ≤ d ∧ R x m
  | [] => ⟨0, fun x hx => absurd hx (List.not_mem_nil _)⟩
  | x :: q => by
    obtain ⟨d, hd⟩ := common_bound R q
    by_cases h : ∃ m, R x m
    · obtain ⟨m, hm⟩ := h
      refine ⟨d + m, fun y hy hR => ?_⟩
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact ⟨m, Nat.le_add_left _ _, hm⟩
      · obtain ⟨n, hn, h⟩ := hd y e hR
        exact ⟨n, Nat.le_trans hn (Nat.le_add_right _ _), h⟩
    · refine ⟨d, fun y hy hR => ?_⟩
      rcases List.mem_cons.1 hy with e | e
      · subst e; exact absurd hR h
      · exact hd y e hR

/-- If a state agrees with a state of `L` on every two pieces, and `L` is closed under majority, then it
agrees with a state of `L` on every finite list of pieces. -/
theorem agree_on_list {L : (K → Bool) → Prop} (closed : Closed L) {s : K → Bool} (any : ∃ t, L t)
    (pairs : ∀ i j, ∃ t, L t ∧ t i = s i ∧ t j = s j) : ∀ (n : Nat) (l : List K), l.length ≤ n →
    ∃ t, L t ∧ ∀ i, i ∈ l → t i = s i := by
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain ⟨t, ht⟩ := any
    have e := List.length_eq_zero.1 (Nat.le_zero.1 hl)
    subst e
    exact ⟨t, ht, fun i hi => absurd hi (List.not_mem_nil _)⟩
  | succ n ih =>
    intro l hl
    match l, hl with
    | [], _ =>
      obtain ⟨t, ht⟩ := any
      exact ⟨t, ht, fun i hi => absurd hi (List.not_mem_nil _)⟩
    | [i], _ =>
      obtain ⟨t, ht, e, _⟩ := pairs i i
      exact ⟨t, ht, fun j hj => by rw [List.mem_singleton.1 hj]; exact e⟩
    | i :: j :: l, hl =>
      match l, hl with
      | [], _ =>
        obtain ⟨t, ht, e, e'⟩ := pairs i j
        refine ⟨t, ht, fun k hk => ?_⟩
        rcases List.mem_cons.1 hk with h | h
        · rw [h]; exact e
        · rw [List.mem_singleton.1 h]; exact e'
      | k :: l, hl =>
        simp only [List.length_cons] at hl
        obtain ⟨t1, h1, e1⟩ := ih (j :: k :: l) (by simp only [List.length_cons]; omega)
        obtain ⟨t2, h2, e2⟩ := ih (i :: k :: l) (by simp only [List.length_cons]; omega)
        obtain ⟨t3, h3, e3⟩ := ih (i :: j :: l) (by simp only [List.length_cons]; omega)
        refine ⟨_, closed t1 t2 t3 h1 h2 h3, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with h | hx
        · subst h
          exact maj_right (e2 x (List.mem_cons_self _ _)) (e3 x (List.mem_cons_self _ _))
        · rcases List.mem_cons.1 hx with h | hx
          · subst h
            exact maj_outer (e1 x (List.mem_cons_self _ _))
              (e3 x (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
          · rcases List.mem_cons.1 hx with h | hx
            · subst h
              exact maj_left (e1 x (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
                (e2 x (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
            · exact maj_left
                (e1 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
                (e2 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))

open Classical in
/-- **Majority describes rules about two pieces.** If the legal states of finitely many pieces are
closed under majority, then they are given by rules about two pieces. This is the converse of
`closed_of_width`. -/
theorem rules_of_closed [Listed K] {L : (K → Bool) → Prop} (closed : Closed L) :
    ∃ F : List (Rule K), Width 2 F ∧ ∀ s, Meets F s ↔ L s := by
  by_cases any : ∃ t, L t
  · let F : List (Rule K) := (Listed.all : List K).bind fun i => (Listed.all : List K).bind fun j =>
      [false, true].bind fun x => [false, true].bind fun y =>
        if ∃ t, L t ∧ t i = x ∧ t j = y then [] else [[(i, !x), (j, !y)]]
    have mem : ∀ c, c ∈ F ↔ ∃ i j x y, (¬ ∃ t, L t ∧ t i = x ∧ t j = y) ∧
        c = [(i, !x), (j, !y)] := by
      intro c
      constructor
      · intro h
        obtain ⟨i, _, h⟩ := List.mem_bind.1 h
        obtain ⟨j, _, h⟩ := List.mem_bind.1 h
        obtain ⟨x, _, h⟩ := List.mem_bind.1 h
        obtain ⟨y, _, h⟩ := List.mem_bind.1 h
        by_cases e : ∃ t, L t ∧ t i = x ∧ t j = y
        · rw [if_pos e] at h; exact absurd h (List.not_mem_nil _)
        · rw [if_neg e] at h; exact ⟨i, j, x, y, e, List.mem_singleton.1 h⟩
      · intro ⟨i, j, x, y, e, h⟩
        refine List.mem_bind.2 ⟨i, Listed.complete i, List.mem_bind.2 ⟨j, Listed.complete j,
          List.mem_bind.2 ⟨x, by cases x <;> simp, List.mem_bind.2 ⟨y, by cases y <;> simp, ?_⟩⟩⟩⟩
        rw [if_neg e, h]
        exact List.mem_cons_self _ _
    refine ⟨F, fun c hc => ?_, fun s => ⟨fun h => ?_, fun h c hc => ?_⟩⟩
    · obtain ⟨_, _, _, _, _, e⟩ := (mem c).1 hc
      rw [e]
      exact Nat.le_refl _
    · obtain ⟨t, ht, e⟩ := agree_on_list closed any (s := s) (fun i j => by
        refine Classical.byContradiction fun no => ?_
        obtain ⟨p, hp, e⟩ := h _ ((mem _).2 ⟨i, j, s i, s j, no, rfl⟩)
        rcases List.mem_cons.1 hp with h | h
        · subst h
          have e' : s i = !s i := e
          revert e'; cases s i <;> simp
        · rw [List.mem_singleton] at h
          subst h
          have e' : s j = !s j := e
          revert e'; cases s j <;> simp) _ Listed.all (Nat.le_refl _)
      have : t = s := funext fun i => e i (Listed.complete i)
      rw [← this]
      exact ht
    · obtain ⟨i, j, x, y, no, e⟩ := (mem c).1 hc
      subst e
      by_cases hx : s i = x
      · by_cases hy : s j = y
        · exact absurd ⟨s, h, hx, hy⟩ no
        · refine ⟨(j, !y), List.mem_cons_of_mem _ (List.mem_cons_self _ _), ?_⟩
          show s j = !y
          revert hy; cases s j <;> cases y <;> simp
      · refine ⟨(i, !x), List.mem_cons_self _ _, ?_⟩
        show s i = !x
        revert hx; cases s i <;> cases x <;> simp
  · refine ⟨[[]], fun c hc => ?_, fun s => ⟨fun h => ?_, fun h => absurd ⟨s, h⟩ any⟩⟩
    · rw [List.mem_singleton.1 hc]; exact Nat.zero_le _
    · obtain ⟨_, hp, _⟩ := h [] (List.mem_singleton.2 rfl)
      exact absurd hp (List.not_mem_nil _)

/-- A walk that shows two positions contains one move between them. -/
theorem Shows.edge {L : (K → Bool) → Prop} {read : (K → Bool) → P} {s t : K → Bool} {p q : P}
    (h : Shows L read s [q, p] t) :
    ∃ a b, L a ∧ L b ∧ read a = p ∧ read b = q ∧ OneMove a b := by
  obtain ⟨l, w⟩ := h
  generalize e : [q, p] = r at w
  induction w with
  | stay => cases e
  | @step _ r t u w move hu ih =>
    by_cases h : read t = read u
    · rw [h, note_same] at e
      exact ih e
    · rw [note_new h] at e
      obtain ⟨e1, e2⟩ := List.cons.inj e
      obtain ⟨_, e3⟩ := w.head
      rw [← e2] at e3
      exact ⟨t, u, w.finish, hu, (List.cons.inj e3).1.symm, e1.symm, move⟩

/-- **Rules about two pieces are enough when every closed solution shrinks.** -/
theorem two_piece_machine [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable)
    (shrink : ∀ p r, Path Z p r p → Alike Z r [p]) :
    ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
      Width 2 F ∧ Plays (Meets F) read Z d := by
  obtain ⟨B, c, good, edges⟩ := board_with_moves undo start shrink Listed.all
  have edges' : ∀ x y, Z.move x y → Shows B.L B.read (c x) [y, x] (c y) := fun x y xy =>
    edges (x, y) (Listed.complete _) xy
  letI := B.listed
  obtain ⟨q, hq⟩ := all_maps (α := B.K) (β := Bool)
  obtain ⟨B', ι, grow, full, joined⟩ := join_list undo B c good edges' q
  letI := B'.listed
  -- Every legal state is joined to the chosen state for its position.
  have home : ∀ s, B'.L s → Together B'.L B'.read s (ι (c (B'.read s))) := by
    intro s hs
    obtain ⟨m, hm, h⟩ := full s hs
    have e : B'.read s = B.read m := h.same.trans (grow.reads hm)
    rw [e]
    exact h.trans (joined m (hq m) hm).symm
  obtain ⟨q', hq'⟩ := all_maps (α := B'.K) (β := Bool)
  obtain ⟨d, hd⟩ := common_bound
    (fun (e : (B'.K → Bool) × (B'.K → Bool)) m => Play B'.L B'.read e.1 0 m e.2)
    (q'.bind fun s => q'.map fun t => (s, t))
  obtain ⟨F, short, same⟩ := rules_of_closed B'.closed
  have e : Meets F = B'.L := funext fun s => propext (same s)
  refine ⟨B'.K, B'.listed, F, B'.read, d + 1, short, ?_⟩
  rw [e]
  refine plays_of_cover (fun p => ⟨ι (c p), grow.legal (good p).1,
    (grow.reads (good p).1).trans (good p).2⟩) B'.follows (fun s t hs ht st => ?_) fun p q pq => ?_
  · have h : Together B'.L B'.read s t := by
      have h1 := home s hs
      have h2 := home t ht
      rw [st] at h1
      exact h1.trans h2.symm
    exact hd (s, t) (List.mem_bind.2 ⟨s, hq' s, List.mem_map.2 ⟨t, hq' t, rfl⟩⟩)
      (play_of_together h)
  · exact (grow _ _ _ (edges' p q pq)).edge

/-- **Exactly which puzzles can be built with rules about two pieces?** Take a finite puzzle. There is
a machine for it with rules about at most two pieces if and only if its moves can be undone and every
closed solution shrinks to nothing through triangles and squares. -/
theorem two_piece_iff (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    (∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
      Width 2 F ∧ Plays (Meets F) read Z d) ↔
    Z.Undoable ∧ ∀ p r, Path Z p r p → Alike Z r [p] := by
  constructor
  · intro ⟨_, _, _, _, _, two, plays⟩
    exact ⟨undoable_of_plays plays, fun _ _ loop =>
      every_loop_shrinks (closed_of_width two) plays loop⟩
  · intro ⟨undo, shrink⟩
    exact two_piece_machine start undo shrink


theorem free_machine [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable)
    (all : ∀ p q, Linked Z p q)
    (shrink : ∀ p r, Path Z p r p → Alike Z r [p]) :
    ∃ (K : Type) (_ : Listed K) (read : (K → Bool) → P) (d : Nat),
      Plays (fun _ => True) read Z d := by
  obtain ⟨B, c, good, edges⟩ := board_with_moves undo start shrink Listed.all
  have edges' : ∀ x y, Z.move x y → Shows B.L B.read (c x) [y, x] (c y) := fun x y xy =>
    edges (x, y) (Listed.complete _) xy
  letI := B.listed
  obtain ⟨q, hq⟩ := all_maps (α := B.K) (β := Bool)
  obtain ⟨B', ι, grow, full, joined⟩ := join_list undo B c good edges' q
  letI := B'.listed
  -- Every legal state is joined to the chosen state for its position.
  have home : ∀ s, B'.L s → Together B'.L B'.read s (ι (c (B'.read s))) := by
    intro s hs
    obtain ⟨m, hm, h⟩ := full s hs
    have e : B'.read s = B.read m := h.same.trans (grow.reads hm)
    rw [e]
    exact h.trans (joined m (hq m) hm).symm
  obtain ⟨q', hq'⟩ := all_maps (α := B'.K) (β := Bool)
  obtain ⟨d, hd⟩ := common_bound
    (fun (e : (B'.K → Bool) × (B'.K → Bool)) m => Play B'.L B'.read e.1 0 m e.2)
    (q'.bind fun s => q'.map fun t => (s, t))
  have e : (fun _ => True) = B'.L := funext fun s => propext ⟨fun _ => B'.free all s, fun _ => trivial⟩
  refine ⟨B'.K, B'.listed, B'.read, d + 1, ?_⟩
  rw [e]
  refine plays_of_cover (fun p => ⟨ι (c p), grow.legal (good p).1,
    (grow.reads (good p).1).trans (good p).2⟩) B'.follows (fun s t hs ht st => ?_) fun p q pq => ?_
  · have h : Together B'.L B'.read s t := by
      have h1 := home s hs
      have h2 := home t ht
      rw [st] at h1
      exact h1.trans h2.symm
    exact hd (s, t) (List.mem_bind.2 ⟨s, hq' s, List.mem_map.2 ⟨t, hq' t, rfl⟩⟩)
      (play_of_together h)
  · exact (grow _ _ _ (edges' p q pq)).edge


#print axioms free_machine
end PuzzleLimits
