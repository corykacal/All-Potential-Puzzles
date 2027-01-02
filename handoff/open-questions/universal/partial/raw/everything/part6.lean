-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ### Second answer: moves of any kind given by a circuit -/

open Classical in
/-- The moves that a walk shows under a reading, one after the other. Each is written as the pair of
the positions before and after it. -/
noncomputable def moves (B : Box V) (read : (V → Bool) → P) :
    (B.Part → Place) → List (B.Part → Place) → List (P × P)
  | _, [] => []
  | a, b :: l => (if read (B.look b) = read (B.look a) then [] else
      [(read (B.look a), read (B.look b))]) ++ moves B read b l

theorem moves_shown (B : Box V) (read : (V → Bool) → P) :
    ∀ (l : List (B.Part → Place)) (a : B.Part → Place),
      moves B read a l = NoIdleLoops.solution read (B.look a) (shown B a l)
  | [], _ => rfl
  | b :: l, a => by
    have ih := moves_shown B read l b
    unfold moves shown
    by_cases h : B.look b = B.look a
    · rw [if_pos h, if_pos (by rw [h]), ih, h]
      rfl
    · rw [if_neg h, ih]
      rfl

/-- The box with the reading `read` is the puzzle `Z` with its exact solutions and its exact loops.
A move of `Z` may change many parts at once.

* `shows`: every position is shown.
* `sound`: every walk of the box shows a solution.
* `full`: every solution is shown, move by move, between any two full arrangements that show its
  ends.
* `loops`: two walks with the same ends can be changed into each other exactly when they show the
  same solution, up to moves that are undone at once. -/
structure Plays (B : Box V) (read : (V → Bool) → P) (Z : UniversalPuzzle.Puzzle P) : Prop where
  shows : ∀ p, ∃ a, B.Fits a ∧ read (B.look a) = p
  sound : ∀ {a l b}, Walk B a l b →
    NoIdleLoops.Solution Z (read (B.look a)) (moves B read a l) (read (B.look b))
  full : ∀ {a b w}, B.Fits a → B.Fits b →
    NoIdleLoops.Solution Z (read (B.look a)) w (read (B.look b)) →
      ∃ l, Walk B a l b ∧ moves B read a l = w
  loops : ∀ {a b l m}, Walk B a l b → Walk B a m b →
    (Deform B a l m ↔ NoIdleLoops.Same NoIdleLoops.swap (moves B read a l) (moves B read a m))

open Classical in
theorem push_short {M : Type} (inv : M → M) (e : M) :
    ∀ l : List M, (NoIdleLoops.push inv e l).length ≤ l.length + 1
  | [] => Nat.le_refl _
  | f :: k => by
    show (if f = inv e then k else e :: f :: k).length ≤ k.length + 1 + 1
    by_cases h : f = inv e
    · rw [if_pos h]; omega
    · rw [if_neg h]; exact Nat.le_refl _

theorem reduce_short {M : Type} (inv : M → M) :
    ∀ l : List M, (NoIdleLoops.reduce inv l).length ≤ l.length
  | [] => Nat.le_refl _
  | e :: l => Nat.le_trans (push_short inv e _) (Nat.succ_le_succ (reduce_short inv l))

/-- **The cheapest play of a class.** Every play can be changed into one that shows exactly the
solution without moves that are undone at once. No play of its class shows fewer moves. -/
theorem Plays.cheapest {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    (A : Plays B read Z) {a b : B.Part → Place} {l} (h : Walk B a l b) :
    ∃ m, Walk B a m b ∧ Deform B a l m ∧
      moves B read a m = NoIdleLoops.reduce NoIdleLoops.swap (moves B read a l) ∧
      ∀ m', Walk B a m' b → Deform B a l m' →
        (moves B read a m).length ≤ (moves B read a m').length := by
  obtain ⟨m, hm, e⟩ := A.full h.first h.last (NoIdleLoops.reduce_solution (A.sound h))
  refine ⟨m, hm, (A.loops h hm).2 (by rw [e]; exact NoIdleLoops.same_reduce _), e,
    fun m' h' d => ?_⟩
  have same := (NoIdleLoops.same_iff NoIdleLoops.swap_swap).1 ((A.loops h h').1 d)
  rw [e, same]
  exact reduce_short _ _

/-- **Exact counts.** -/
theorem Plays.counts {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    (A : Plays B read Z) {a b : B.Part → Place} (ha : B.Fits a) (hb : B.Fits b) (k : Nat) :
    (∃ l, Walk B a l b ∧ (moves B read a l).length = k) ↔
      Z.Route (read (B.look a)) k (read (B.look b)) := by
  constructor
  · rintro ⟨l, h, rfl⟩
    exact (A.sound h).route
  · intro r
    obtain ⟨w, e, h⟩ := NoIdleLoops.solution_of_route r
    obtain ⟨l, hl, e'⟩ := A.full ha hb h
    exact ⟨l, hl, by rw [e', e]⟩

/-- An exact machine whose box keeps its loops is an exact box. -/
theorem plays_of {B : Box V} {read : (V → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    {L : (V → Bool) → Prop} {d : Nat} (A : Keeps B L) (E : NoIdleLoops.Exact L read Z d) :
    Plays B read Z where
  shows p := by
    obtain ⟨s, hs, e⟩ := E.shown p
    obtain ⟨a, ha, e'⟩ := A.fill s hs
    exact ⟨a, ha, by rw [e', e]⟩
  sound h := by
    rw [moves_shown]
    exact E.sound (walk_iff.1 (A.play h))
  full ha hb h := by
    obtain ⟨w, hw, e, -⟩ := E.full (A.fit _ ha) (A.fit _ hb) h
    obtain ⟨l, hl, e'⟩ := A.lift ha hb (walk_iff.2 hw)
    exact ⟨l, hl, by rw [moves_shown, e', e]⟩
  loops h k := by
    rw [moves_shown, moves_shown, A.loops h k, deform_iff]
    exact E.loops (walk_iff.1 (A.play h)) (walk_iff.1 (A.play k))

/-- The box of a machine of `NoIdleLoops.lean`. Every piece of the machine has a plate that shows
it, and every rule has a rod. -/
theorem machine_plays {K : Type} [PlatesOnRods.Listed K] {F : List (Rule K)}
    (small : ∀ c, c ∈ F → c.length ≤ 3) {read : (K → Bool) → P} {Z : UniversalPuzzle.Puzzle P}
    {d : Nat} (E : NoIdleLoops.Exact (Meets F) read Z d) :
    Plays (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))) read Z ∧
      (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Single ∧
      (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Made
        (PlatesOnRods.low (PlatesOnRods.size K) (trim (F.map PlatesOnRods.lift)).length)
        (PlatesOnRods.high (PlatesOnRods.size K) (trim (F.map PlatesOnRods.lift)).length) ∧
      PlatesOnRods.size (PlatesOnRods.box (trim (F.map PlatesOnRods.lift))).Part ≤
        PlatesOnRods.size K + F.length := by
  have small' : ∀ c, c ∈ F.map PlatesOnRods.lift → c.length ≤ 3 := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    rw [PlatesOnRods.lift, List.length_map]
    exact small d hd
  have A : LoopsKept.SameLoops (Sum.inl : K → K ⊕ Empty) (Meets F)
      (Meets (F.map PlatesOnRods.lift)) := by
    have A := ThreeCopies.renamed (Sum.inl : K → K ⊕ Empty)
      (fun i => match i with | .inl k => k | .inr e => e.elim)
      (fun i => match i with | .inl _ => rfl | .inr e => e.elim) (fun _ => rfl) (S := Meets F)
    have e : (fun s => Meets F (LoopsKept.look (Sum.inl : K → K ⊕ Empty) s)) =
        Meets (F.map PlatesOnRods.lift) := by
      funext s
      apply propext
      have h := PlatesOnRods.lift_written (F := F) (x := fun k => s (.inl k))
        (h := fun e => s (.inr e))
      unfold PlatesOnRods.Written at h
      rw [← PlatesOnRods.join_parts] at h
      exact h.symm
    rw [e] at A
    exact A
  have keep := rules_keep small' A
  rw [← trim_meets (F.map PlatesOnRods.lift)] at A
  have small'' : ∀ c, c ∈ trim (F.map PlatesOnRods.lift) → c.length ≤ 3 :=
    fun c hc => small' c (trim_mem.1 hc).1
  obtain ⟨-, single, made, parts⟩ := PlatesOnRods.rules_box _ small'' (same_puzzle A)
  have z : PlatesOnRods.size Empty = 0 := rfl
  have total : PlatesOnRods.size (K ⊕ Empty) = PlatesOnRods.size K := by
    rw [PlatesOnRods.size_sum, z]; rfl
  rw [total] at made
  refine ⟨plays_of keep E, single, made, ?_⟩
  rw [parts, z]
  have := trim_length (F.map PlatesOnRods.lift)
  rw [List.length_map] at this
  omega

/-- **Size, rules, loops and prices at once for moves of any kind.** The positions of a puzzle are
pictures of `n` bits, and a circuit of `g` NAND gates tells of two different pictures whether a move
joins them. A move may change many bits at once, like a turn of the Rubik's Cube. Every move is
reversible. Then there is a closed box of at most `64 n + 10 g + 57` loose solid blocks, with a
reading of its plates, that has exactly the solutions and exactly the loops of the puzzle. Here the
loops are those of the graph of positions and moves. -/
theorem pictures_all [UniversalPuzzle.Listed V] {g : Nat} {Z : UniversalPuzzle.Puzzle P}
    (undo : Z.Undoable) {pos : (V → Bool) → P} (onto : ∀ p, ∃ x, pos x = p)
    (inj : ∀ x y, pos x = pos y → x = y)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (out : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (right : UniversalPuzzle.Right C out (fun e => e.elim) pos Z) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → P) (lo hi : Place),
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 64 * UniversalPuzzle.size V + 10 * g + 57 ∧
      (PlatesOnRods.box F).Made lo hi ∧ Plays (PlatesOnRods.box F) read Z := by
  obtain ⟨K, list, F, read, short, count, size, exact⟩ :=
    NoIdleLoops.small_exact_pictures undo onto inj C out right
  let here : PlatesOnRods.Listed K := ⟨list.all, list.complete⟩
  have size : PlatesOnRods.size K = 19 * UniversalPuzzle.size V + 3 * g + 19 := size
  obtain ⟨plays, -, made, parts⟩ := machine_plays (F := F) short exact
  refine ⟨K, here, _, read, _, _, ?_, made, plays⟩
  refine Nat.le_trans parts ?_
  rw [size]
  have count : F.length = 45 * UniversalPuzzle.size V + 7 * g + 38 := count
  rw [count]
  omega

/-- The same when only some pictures show a position. The circuit gives three answers about two
pictures: whether the first shows a position, whether the second does, and whether a move joins
them. At most `94 n + 10 g + 117` blocks are enough. -/
theorem puzzle_all [UniversalPuzzle.Listed V] {g : Nat} {Z : UniversalPuzzle.Puzzle P}
    (undo : Z.Undoable) (start : P) (main : P → V → Bool) (inj : ∀ p q, main p = main q → p = q)
    (C : UniversalPuzzle.Gates (UniversalPuzzle.Input V Empty) g)
    (a b c : UniversalPuzzle.Input V Empty ⊕ Fin g)
    (ha : ∀ x y, UniversalPuzzle.Says C a (fun e => e.elim) x y ↔ ∃ p, x = main p)
    (hb : ∀ x y, UniversalPuzzle.Says C b (fun e => e.elim) x y ↔ ∃ p, y = main p)
    (hc : ∀ p q, p ≠ q →
      (UniversalPuzzle.Says C c (fun e => e.elim) (main p) (main q) ↔ Z.move p q)) :
    ∃ (K : Type) (_ : PlatesOnRods.Listed K) (F : List (Rule (K ⊕ Empty)))
      (read : (K → Bool) → P) (lo hi : Place),
      PlatesOnRods.size (PlatesOnRods.box F).Part ≤ 94 * UniversalPuzzle.size V + 10 * g + 117 ∧
      (PlatesOnRods.box F).Made lo hi ∧ Plays (PlatesOnRods.box F) read Z := by
  obtain ⟨K, list, F, read, short, count, size, exact⟩ :=
    NoIdleLoops.small_exact undo start main inj C a b c ha hb hc
  let here : PlatesOnRods.Listed K := ⟨list.all, list.complete⟩
  have size : PlatesOnRods.size K = 28 * UniversalPuzzle.size V + 3 * g + 37 := size
  obtain ⟨plays, -, made, parts⟩ := machine_plays (F := F) short exact
  refine ⟨K, here, _, read, _, _, ?_, made, plays⟩
  refine Nat.le_trans parts ?_
  rw [size]
  have count : F.length = 66 * UniversalPuzzle.size V + 7 * g + 80 := count
  rw [count]
  omega
