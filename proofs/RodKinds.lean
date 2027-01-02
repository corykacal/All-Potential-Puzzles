/-!
Which kinds of rods make which puzzles.

Prepend `UniversalPuzzle.lean`, `PuzzleLimits.lean` and `PlatesOnRods.lean`.

A plate has two places, in and out. A rod is a wish list about some plates, and at least one wish has
to come true. A kit is a collection of kinds of rods. A kind is given by its number of wishes for in
and its number of wishes for out. A kit makes a puzzle if some finite machine of plates and rods from
the kit shows every position and plays exactly the solutions of the puzzle, with their lengths. Any
number of plates may be hidden.

What a puzzle maker should take away. Three jobs have to be done: hold two plates apart, keep one of
two plates in, and join three plates in one rule. A kit that does all three jobs makes every finite
puzzle with reversible moves. A kit that misses one of them can't even make a ring of five positions
in which the player has to go all the way round.

What is proved:

* `two_kinds`. Blockers "never both in" and rods "one of these three is in" are enough together.
  Blockers alone fail for the ring of five, however many plates a blocker names, and so do rods of the
  second kind alone.
* `no_single_kind` and `one_kind_iff`. One kind of rod is enough exactly when it has at least two
  wishes for in and at least two wishes for out. So it has to name four plates.
* `ring_decides` and `rubik_decides`. A kit makes every finite reversible puzzle exactly when it makes
  the ring of five positions, and exactly when it makes the Rubik's Cube. Both hold exactly for the
  strong kits (`Strong`).
* `kit_iff`. What every kit can make. A kit makes a puzzle if and only if the moves are reversible and
  one of two things holds. The kit is strong, or every round trip of the puzzle shrinks through
  triangles and squares and the puzzle is in one piece or the kit can keep regions apart (`Parting`).

What was known. Gopalan, Kolaitis, Maneva and Papadimitriou (2006, https://arxiv.org/abs/cs/0609072),
with the correction by Schwerdtfeger (2013, https://arxiv.org/abs/1312.4524), sort kinds of rules by
what connected solution spaces they can express. A targeted search found no source for the list of
puzzles that a weak kit can make. That is not a proof that none exists.

What is not covered. Rods here are wish lists. Rods with other rules, such as "never all alike", are
not treated. Puzzles with one-way moves need a latch as well, see `OneLatch.lean`.
-/

namespace RodKinds

open UniversalPuzzle PuzzleLimits

variable {I J K P : Type}

/-! ### Rules that lean to one side -/

/-- The rule asks for at most one plate to be at the place `b`. -/
def OneWish (b : Bool) (c : Rule I) : Prop := ∀ i j, (i, b) ∈ c → (j, b) ∈ c → i = j

/-- An *upward* rule asks for at most one plate to be out. -/
abbrev Upward (c : Rule I) : Prop := OneWish false c

/-- A *downward* rule asks for at most one plate to be in. -/
abbrev Downward (c : Rule I) : Prop := OneWish true c

/-- Two states are combined. With `b = true` a plate is in when it is in in both states. With
`b = false` a plate is in when it is in in one of them. -/
def pool (b : Bool) (s t : I → Bool) : I → Bool := fun i => if s i = b then t i else !b

theorem pool_true (s t : I → Bool) : pool true s t = fun i => s i && t i := by
  funext i
  unfold pool
  cases s i <;> simp

theorem pool_false (s t : I → Bool) : pool false s t = fun i => s i || t i := by
  funext i
  unfold pool
  cases s i <;> simp

theorem pool_meets {b : Bool} {F : List (Rule I)} (one : ∀ c, c ∈ F → OneWish b c)
    {s t : I → Bool} (hs : Meets F s) (ht : Meets F t) : Meets F (pool b s t) := by
  intro c hc
  obtain ⟨⟨i, x⟩, hi, ei⟩ := hs c hc
  obtain ⟨⟨j, y⟩, hj, ej⟩ := ht c hc
  simp only at ei ej
  by_cases hx : x = b
  · by_cases hy : y = b
    · subst hx
      subst hy
      have e := one c hc i j hi hj
      subst e
      exact ⟨_, hi, by show (if s i = _ then t i else _) = _; rw [if_pos ei, ej]⟩
    · refine ⟨_, hj, ?_⟩
      show (if s j = b then t j else !b) = y
      split
      · exact ej
      · revert hy; cases y <;> cases b <;> simp
  · refine ⟨_, hi, ?_⟩
    show (if s i = b then t i else !b) = x
    rw [if_neg (by rw [ei]; exact hx)]
    revert hx; cases x <;> cases b <;> simp

/-- **Upward rules keep unions.** If two states meet all rules, then so does the state in which a
plate is in when it is in in one of the two. -/
theorem closed_or {F : List (Rule I)} (up : ∀ c, c ∈ F → Upward c) {s t : I → Bool}
    (hs : Meets F s) (ht : Meets F t) : Meets F fun i => s i || t i := by
  rw [← pool_false]
  exact pool_meets up hs ht

/-- **Downward rules keep intersections.** -/
theorem closed_and {F : List (Rule I)} (down : ∀ c, c ∈ F → Downward c) {s t : I → Bool}
    (hs : Meets F s) (ht : Meets F t) : Meets F fun i => s i && t i := by
  rw [← pool_true]
  exact pool_meets down hs ht

open Classical in
/-- Plate `i` is put at the place `b`. All other plates stay. -/
noncomputable def put (v : I → Bool) (i : I) (b : Bool) : I → Bool := fun j => if j = i then b else v j

theorem put_at (v : I → Bool) (i : I) (b : Bool) : put v i b i = b := if_pos rfl

theorem put_ne (v : I → Bool) {i j : I} (b : Bool) (h : j ≠ i) : put v i b j = v j := if_neg h

theorem put_self (v : I → Bool) (i : I) : put v i (v i) = v := by
  funext j
  by_cases h : j = i
  · rw [h, put_at]
  · rw [put_ne _ _ h]

theorem put_put (v : I → Bool) (i : I) (a b : Bool) : put (put v i a) i b = put v i b := by
  funext j
  by_cases h : j = i
  · rw [h, put_at, put_at]
  · rw [put_ne _ _ h, put_ne _ _ h, put_ne _ _ h]

theorem put_swap (v : I → Bool) {i j : I} (h : i ≠ j) (a b : Bool) :
    put (put v i a) j b = put (put v j b) i a := by
  funext k
  by_cases hi : k = i
  · subst hi
    rw [put_ne _ _ h, put_at, put_at]
  · by_cases hj : k = j
    · subst hj
      rw [put_at, put_ne _ _ hi, put_at]
    · rw [put_ne _ _ hj, put_ne _ _ hi, put_ne _ _ hi, put_ne _ _ hj]

/-- **No plate holds another.** Whenever either of two plates can leave the place `b`, both can. -/
def Corner (b : Bool) (L : (I → Bool) → Prop) : Prop := ∀ v i j, i ≠ j → v i = b → v j = b →
  L v → L (put v i (!b)) → L (put v j (!b)) → L (put (put v i (!b)) j (!b))

/-- Sets that are closed under one of the two operations have this property. -/
theorem corner_of_pool {b : Bool} {L : (I → Bool) → Prop}
    (closed : ∀ s t, L s → L t → L (pool b s t)) : Corner b L := by
  intro v i j ij vi vj _ hi hj
  have e : put (put v i (!b)) j (!b) = pool b (put v i (!b)) (put v j (!b)) := by
    funext k
    unfold pool
    by_cases ki : k = i
    · subst ki
      rw [put_ne _ _ ij, put_at, if_neg (by cases b <;> simp)]
    · by_cases kj : k = j
      · subst kj
        rw [put_at, put_ne _ _ ki, if_pos vj, put_at]
      · rw [put_ne _ _ kj, put_ne _ _ ki, put_ne _ _ kj]
        split
        · rfl
        · rename_i h
          revert h; cases v k <;> cases b <;> simp
  rw [e]
  exact closed _ _ hi hj

theorem corner_of_rules {b : Bool} {F : List (Rule I)} (one : ∀ c, c ∈ F → OneWish b c) :
    Corner b (Meets F) := corner_of_pool fun _ _ hs ht => pool_meets one hs ht

/-! ### Small changes of solutions -/

/-- **Every round trip shrinks.** Every closed solution can be changed into the solution without
moves by small changes around triangles and squares. -/
def Shrinks (Z : Puzzle P) : Prop := ∀ p r, Path Z p r p → Alike Z r [p]

section Lists

variable {Z : Puzzle P} {p q : P}

theorem alike_right {l m : List P} (h : Alike Z l m) (k : List P) : Alike Z (l ++ k) (m ++ k) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons p _ ih => exact ih.cons p
  | back l a b => exact .back (l ++ k) a b
  | triangle l a b c => exact .triangle (l ++ k) a b c
  | square l a b c d => exact .square (l ++ k) a b c d

theorem alike_left {l m : List P} (h : Alike Z l m) : ∀ k : List P, Alike Z (k ++ l) (k ++ m)
  | [] => h
  | p :: k => (alike_left h k).cons p

/-- There and back again is no trip at all. -/
theorem there_and_back (undo : Z.Undoable) {r : List P} (path : Path Z p r q) :
    Alike Z (r ++ r.reverse.tail) [q] := by
  induction path with
  | stay => exact .refl _
  | @move r q q' path m ih =>
    obtain ⟨r', e⟩ := path.head
    have e' : (q' :: r).reverse.tail = r.reverse.tail ++ [q'] := by
      rw [List.reverse_cons]
      cases h : r.reverse with
      | nil =>
        rw [e] at h
        simp at h
      | cons x l => rfl
    rw [e', List.cons_append, ← List.append_assoc]
    exact ((alike_right ih [q']).cons q').trans (.back [] (undo _ _ m) m)

/-- If a round trip does not change the way on which one came, then it shrinks. -/
theorem shrinks_of_absorbed (undo : Z.Undoable) {x r : List P} (path : Path Z p r q)
    (h : Alike Z (x ++ r) r) : Alike Z (x ++ [q]) [q] := by
  have back := there_and_back undo path
  have h' := alike_right h r.reverse.tail
  rw [List.append_assoc] at h'
  exact ((alike_left back x).symm.trans h').trans back

end Lists

/-! ### Why every round trip shrinks -/

section Rises

variable {b : Bool} {L : (K → Bool) → Prop} {D : List K} {read : (K → Bool) → P} {Z : Puzzle P}
  {m m' s t u v : K → Bool} {l : List K} {r r' : List P}

/-- A play in which every move takes a plate of the list `D` to the place `b`. -/
inductive Rise (b : Bool) (L : (K → Bool) → Prop) (D : List K) (read : (K → Bool) → P)
    (m : K → Bool) : List P → (K → Bool) → Prop
  | stay : L m → Rise b L D read m [read m] m
  | step {r t u i} : Rise b L D read m r t → i ∈ D → t i = !b → u i = b →
      (∀ j, j ≠ i → u j = t j) → L u → Rise b L D read m (note (read t) (read u) r) u

theorem Rise.start (h : Rise b L D read m r v) : L m := by
  induction h with
  | stay h => exact h
  | step _ _ _ _ _ _ ih => exact ih

theorem Rise.finish (h : Rise b L D read m r v) : L v := by cases h <;> assumption

theorem Rise.head (h : Rise b L D read m r v) : ∃ r', r = read v :: r' := by
  induction h with
  | stay _ => exact ⟨[], rfl⟩
  | @step r t u _ _ _ _ _ _ _ ih =>
    by_cases e : read t = read u
    · rw [e, note_same, ← e]; exact ih
    · rw [note_new e]; exact ⟨_, rfl⟩

theorem Rise.path (follows : Follows L read Z) (h : Rise b L D read m r v) :
    Path Z (read m) r (read v) := by
  induction h with
  | stay _ => exact .stay
  | @step r t u i h _ ti ui rest hu ih =>
    have move : OneMove t u := ⟨i, by rw [ti, ui]; cases b <;> simp, rest⟩
    by_cases e : read t = read u
    · rw [e, note_same, ← e]; exact ih
    · rw [note_new e]
      exact .move ih ((follows _ _ h.finish hu move).resolve_left e)

/-- No plate of the list can leave the place `b`. -/
def Low (b : Bool) (L : (K → Bool) → Prop) (D : List K) (m : K → Bool) : Prop :=
  ∀ i, i ∈ D → m i = b → ¬ L (put m i (!b))

/-- How many plates of the list are at the place `b`. -/
def count (b : Bool) (D : List K) (v : K → Bool) : Nat := (D.filter fun i => v i == b).length

theorem count_lt {i : K} (hi : i ∈ D) (ti : t i = !b) (ui : u i = b)
    (rest : ∀ j, j ≠ i → u j = t j) : count b D t < count b D u := by
  have sub : ∀ j, t j = b → u j = b := fun j h => by
    by_cases ji : j = i
    · rw [ji, ui]
    · rw [rest j ji, h]
  have le : ∀ D : List K, count b D t ≤ count b D u := by
    intro D
    induction D with
    | nil => exact Nat.le_refl _
    | cons j D ih =>
      unfold count at ih ⊢
      by_cases h : t j = b
      · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_pos (by simp [sub j h])]
        exact Nat.succ_le_succ ih
      · rw [List.filter_cons_of_neg (by simp [h])]
        by_cases h' : u j = b
        · rw [List.filter_cons_of_pos (by simp [h'])]
          exact Nat.le_succ_of_le ih
        · rw [List.filter_cons_of_neg (by simp [h'])]
          exact ih
  induction D with
  | nil => exact absurd hi (List.not_mem_nil _)
  | cons j D ih =>
    unfold count at ih le ⊢
    by_cases ji : i = j
    · subst ji
      rw [List.filter_cons_of_neg (by rw [ti]; cases b <;> simp),
        List.filter_cons_of_pos (by simp [ui])]
      exact Nat.lt_succ_of_le (le D)
    · have hD := ih ((List.mem_cons.1 hi).resolve_left ji)
      by_cases h : t j = b
      · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_pos (by simp [sub j h])]
        exact Nat.succ_lt_succ hD
      · rw [List.filter_cons_of_neg (by simp [h])]
        by_cases h' : u j = b
        · rw [List.filter_cons_of_pos (by simp [h'])]
          exact Nat.lt_succ_of_lt hD
        · rw [List.filter_cons_of_neg (by simp [h'])]
          exact hD

/-- Every legal state can be reached from a low state by such a play. -/
theorem rise_exists : ∀ (n : Nat) {v : K → Bool}, count b D v ≤ n → L v →
    ∃ m r, Low b L D m ∧ Rise b L D read m r v := by
  intro n
  induction n with
  | zero =>
    intro v hn hv
    refine ⟨v, _, fun i hi vi _ => ?_, .stay hv⟩
    have := count_lt (t := put v i (!b)) hi (put_at _ _ _) vi fun j h => (put_ne _ _ h).symm
    omega
  | succ n ih =>
    intro v hn hv
    by_cases low : Low b L D v
    · exact ⟨v, _, low, .stay hv⟩
    · obtain ⟨i, h⟩ := Classical.not_forall.1 low
      have hi : i ∈ D := Classical.byContradiction fun c => h fun a => absurd a c
      have vi : v i = b := Classical.byContradiction fun c => h fun _ a => absurd a c
      have hp : L (put v i (!b)) := Classical.byContradiction fun c => h fun _ _ => c
      have rest : ∀ j, j ≠ i → v j = put v i (!b) j := fun j h => (put_ne _ _ h).symm
      have less := count_lt (D := D) hi (put_at v i (!b)) vi rest
      obtain ⟨m, r, low, rise⟩ := ih (by omega) hp
      exact ⟨m, _, low, .step rise hi (put_at _ _ _) vi rest hv⟩

/-- **All ways down are alike.** Two such plays that come from low states and end in the same state
begin in the same state, and they show the same solution up to small changes. -/
theorem rise_alike (corner : Corner b L) (follows : Follows L read Z) : ∀ (n : Nat)
    {v m m' : K → Bool} {r r' : List P}, count b D v ≤ n → Low b L D m → Low b L D m' →
    Rise b L D read m r v → Rise b L D read m' r' v → m = m' ∧ Alike Z r r' := by
  -- The last state of such a play is not low.
  have high : ∀ {t u : K → Bool} {i : K}, i ∈ D → t i = (!b) → u i = b →
      (∀ j, j ≠ i → u j = t j) → L t → ¬ Low b L D u := by
    intro t u i hi ti ui rest ht low
    refine low i hi ui ?_
    have e : put u i (!b) = t := by
      funext j
      by_cases h : j = i
      · rw [h, put_at, ti]
      · rw [put_ne _ _ h, rest j h]
    rw [e]
    exact ht
  intro n
  induction n with
  | zero =>
    intro v m m' r r' hn low low' X Y
    cases X with
    | stay _ =>
      cases Y with
      | stay _ => exact ⟨rfl, .refl _⟩
      | step h hi ti ui rest _ => exact absurd low (high hi ti ui rest h.finish)
    | step h hi ti ui rest _ =>
      have := count_lt hi ti ui rest
      omega
  | succ n ih =>
    intro v m m' r r' hn low low' X Y
    cases X with
    | stay _ =>
      cases Y with
      | stay _ => exact ⟨rfl, .refl _⟩
      | step h hi ti ui rest _ => exact absurd low (high hi ti ui rest h.finish)
    | @step r1 a _ i X1 hi ai vi resta hv =>
      cases Y with
      | stay _ => exact absurd low' (high hi ai vi resta X1.finish)
      | @step r2 c _ j Y1 hj cj vj restc _ =>
        have less := count_lt hi ai vi resta
        have less' := count_lt hj cj vj restc
        have ea : a = put v i (!b) := by
          funext x
          by_cases h : x = i
          · rw [h, put_at, ai]
          · rw [put_ne _ _ h, resta x h]
        have ec : c = put v j (!b) := by
          funext x
          by_cases h : x = j
          · rw [h, put_at, cj]
          · rw [put_ne _ _ h, restc x h]
        by_cases ij : i = j
        · subst ij
          have ac : a = c := ea.trans ec.symm
          subst ac
          obtain ⟨e, h⟩ := ih (by omega) low low' X1 Y1
          exact ⟨e, h.note _ _⟩
        · have hd : L (put (put v i (!b)) j (!b)) :=
            corner v i j ij vi vj hv (ea ▸ X1.finish) (ec ▸ Y1.finish)
          obtain ⟨m3, r3, low3, W⟩ := rise_exists (b := b) (D := D) (read := read) _
            (Nat.le_refl _) hd
          have aj : a j = b := by rw [← resta j (Ne.symm ij), vj]
          have ci : c i = b := by rw [← restc i ij, vi]
          have A := W.step hj (put_at _ _ _) aj
            (fun x h => by rw [put_ne _ _ h, ea]) X1.finish
          have C := W.step hi (by rw [put_swap _ ij, put_at]) ci
            (fun x h => by rw [put_swap _ ij, put_ne _ _ h, ec]) Y1.finish
          obtain ⟨e1, h1⟩ := ih (by omega) low low3 X1 A
          obtain ⟨e2, h2⟩ := ih (by omega) low' low3 Y1 C
          obtain ⟨r4, e4⟩ := W.head
          subst e4
          have nb : b ≠ !b := by cases b <;> simp
          have sq := square_alike (Z := Z) r4
            (follows _ _ hd X1.finish ⟨j, by rw [put_at, aj]; exact nb,
              fun x h => by rw [put_ne _ _ h, ea]⟩)
            (follows _ _ X1.finish hv ⟨i, by rw [vi, ai]; exact nb, resta⟩)
            (follows _ _ hd Y1.finish ⟨i, by rw [put_swap _ ij, put_at, ci]; exact nb,
              fun x h => by rw [put_swap _ ij, put_ne _ _ h, ec]⟩)
            (follows _ _ Y1.finish hv ⟨j, by rw [vj, cj]; exact nb, restc⟩)
          exact ⟨e1.trans e2.symm, ((h1.note _ _).trans sq).trans (h2.note _ _).symm⟩

/-- Take any play from `s` to `t`. Going up to `s` and then along the play is the same, up to small
changes, as going up to `t`. -/
theorem rise_tour (corner : Corner b L) (follows : Follows L read Z) (undo : Z.Undoable)
    {rs : List P} (low : Low b L D m) (X : Rise b L D read m rs s) (T : Tour L read s l r t) :
    (∀ i, i ∈ l → i ∈ D) → ∀ {m' rt}, Low b L D m' → Rise b L D read m' rt t →
      m' = m ∧ ∃ x, r = x ++ [read s] ∧ Alike Z (x ++ rs) rt := by
  induction T with
  | stay _ =>
    intro _ m' rt low' Y
    obtain ⟨e, h⟩ := rise_alike corner follows _ (Nat.le_refl _) low' low Y X
    exact ⟨e, [], rfl, h.symm⟩
  | @step l r t u i T a rest hu ih =>
    intro sub m' rt low' Y
    have hi : i ∈ D := sub i (List.mem_cons_self _ _)
    have sub' : ∀ j, j ∈ l → j ∈ D := fun j hj => sub j (List.mem_cons_of_mem _ hj)
    by_cases ti : t i = b
    · -- The plate leaves the place `b`.
      have ui : u i = !b := by
        revert a; rw [ti]; cases u i <;> cases b <;> simp
      have Y' := Y.step hi ui ti (fun j hj => (rest j hj).symm) T.finish
      obtain ⟨e, x, ex, h⟩ := ih sub' low' Y'
      refine ⟨e, ?_⟩
      by_cases same : read t = read u
      · rw [same, note_same] at h ⊢
        exact ⟨x, ex, h⟩
      · rw [note_new (Ne.symm same)] at h
        rw [note_new same]
        refine ⟨read u :: x, by rw [ex]; rfl, ?_⟩
        obtain ⟨r', e'⟩ := Y.head
        subst e'
        have tu := (follows _ _ T.finish hu ⟨i, a, rest⟩).resolve_left same
        exact (h.cons _).trans (.back _ (undo _ _ tu) tu)
    · -- The plate goes to the place `b`.
      have ti' : t i = !b := by revert ti; cases t i <;> cases b <;> simp
      have ui : u i = b := by revert a; rw [ti']; cases u i <;> cases b <;> simp
      obtain ⟨m1, r1, low1, Y1⟩ := rise_exists (b := b) (D := D) (read := read) _
        (Nat.le_refl _) T.finish
      obtain ⟨e, x, ex, h⟩ := ih sub' low1 Y1
      obtain ⟨e', h'⟩ := rise_alike corner follows _ (Nat.le_refl _) low1 low'
        (Y1.step hi ti' ui rest hu) Y
      refine ⟨e'.symm.trans e, ?_⟩
      by_cases same : read t = read u
      · rw [same, note_same] at h' ⊢
        exact ⟨x, ex, h.trans h'⟩
      · rw [note_new same] at h' ⊢
        exact ⟨read u :: x, by rw [ex]; rfl, (h.cons _).trans h'⟩

/-- **Every play that comes back to its first state shows a solution that shrinks.** -/
theorem tour_shrinks (corner : Corner b L) (follows : Follows L read Z) (undo : Z.Undoable)
    (T : Tour L read s l r s) : Alike Z r [read s] := by
  obtain ⟨m, rs, low, X⟩ := rise_exists (b := b) (D := l) (read := read) _ (Nat.le_refl _) T.start
  obtain ⟨_, x, ex, h⟩ := rise_tour corner follows undo low X T (fun _ h => h) low X
  rw [ex]
  exact shrinks_of_absorbed undo (X.path follows) h

end Rises

/-- **Main point of Part 1.** Take a machine in which no plate holds another at the place `b`. If it
plays a puzzle, whatever its reading, then every round trip of the puzzle shrinks. -/
theorem corner_shrinks {b : Bool} {L : (K → Bool) → Prop} (corner : Corner b L)
    {read : (K → Bool) → P} {Z : Puzzle P} {d : Nat} (T : Plays L read Z d) : Shrinks Z := by
  intro p r loop
  obtain ⟨s, hs, e⟩ := T.shows p
  obtain ⟨l, tour⟩ := lift_path T loop hs e hs e
  have h := tour_shrinks corner (follows_of_plays T) (undoable_of_plays T) tour
  rw [e] at h
  exact h

/-- **Rules that lean to one side never make a hole.** Suppose that every rule of a machine asks for
at most one plate to be out, or that every rule asks for at most one plate to be in, or that every
rule names at most two plates. The rules may be as long as you like in the first two cases. There may
be any number of plates, hidden ones included, and any reading. If the machine plays a puzzle, then
every round trip of the puzzle shrinks to nothing. -/
theorem poor_shrinks {F : List (Rule K)}
    (poor : (∀ c, c ∈ F → Upward c) ∨ (∀ c, c ∈ F → Downward c) ∨ Width 2 F)
    {read : (K → Bool) → P} {Z : Puzzle P} {d : Nat} (T : Plays (Meets F) read Z d) :
    Shrinks Z := by
  rcases poor with h | h | h
  · exact corner_shrinks (corner_of_rules h) T
  · exact corner_shrinks (corner_of_rules h) T
  · exact fun _ _ loop => every_loop_shrinks (closed_of_width h) T loop

/-! ### Puzzles that are out of reach -/

/-- Rings of five or more positions have a round trip that does not shrink. -/
theorem ring_hole {n : Nat} (big : 5 ≤ n) : ¬ Shrinks (ring n) := by
  intro shrinks
  obtain ⟨r, path, e⟩ := ring_round big
  have h := ((shrinks _ _ path).wind big).2
  rw [e] at h
  have h' : (n : Int) = 0 := h
  omega

/-- The Petersen graph has such a round trip. -/
theorem petersen_hole : ¬ Shrinks petersen := by
  intro shrinks
  have round : petersen.Route (0, false) 5 (0, false) :=
    .move (q := (4, false)) (.move (q := (3, false)) (.move (q := (2, false))
      (.move (q := (1, false)) (.move (q := (0, false)) .stay (Or.inl rfl)) (Or.inl rfl))
      (Or.inl rfl)) (Or.inl rfl)) (Or.inl rfl)
  obtain ⟨r, e, path⟩ := path_of_route round
  have h := (shrinks _ _ path).parity petersen_undoable petersen_free
  rw [e] at h
  exact absurd h (by decide)

/-- The Rubik's Cube has such a round trip. -/
theorem rubik_hole : ¬ Shrinks rubik := by
  intro shrinks
  obtain ⟨finite⟩ := cube_listed
  letI := finite
  obtain ⟨_, _, F, read, d, two, plays⟩ :=
    (two_piece_iff Cube (after []) rubik).2 ⟨rubik_undoable, shrinks⟩
  exact rubik_needs_three two read d plays

/-- The rule "never all of these plates in". -/
def blocker (l : List I) : Rule I := l.map fun i => (i, false)

/-- The rule "at least one of these plates is in". -/
def support (l : List I) : Rule I := l.map fun i => (i, true)

theorem blocker_down (l : List I) : Downward (blocker l) := by
  intro i j hi _
  obtain ⟨_, _, e⟩ := List.mem_map.1 hi
  exact absurd (congrArg Prod.snd e) (by simp)

theorem support_up (l : List I) : Upward (support l) := by
  intro i j hi _
  obtain ⟨_, _, e⟩ := List.mem_map.1 hi
  exact absurd (congrArg Prod.snd e) (by simp)

/-- **Blockers alone never make a ring of five**, however long they are and however many plates and
hidden plates there are. -/
theorem blockers_alone {F : List (Rule K)} (only : ∀ c, c ∈ F → ∃ l, c = blocker l)
    (read : (K → Bool) → Fin 5) (d : Nat) : ¬ Plays (Meets F) read (ring 5) d := fun T =>
  ring_hole (Nat.le_refl 5) (poor_shrinks (.inr (.inl fun c hc => by
    obtain ⟨l, e⟩ := only c hc
    exact e ▸ blocker_down l)) T)

/-- **Rods of the kind "one of these plates is in" alone never make a ring of five**, however many
plates each of them names. -/
theorem supports_alone {F : List (Rule K)} (only : ∀ c, c ∈ F → ∃ l, c = support l)
    (read : (K → Bool) → Fin 5) (d : Nat) : ¬ Plays (Meets F) read (ring 5) d := fun T =>
  ring_hole (Nat.le_refl 5) (poor_shrinks (.inl fun c hc => by
    obtain ⟨l, e⟩ := only c hc
    exact e ▸ support_up l) T)

/-- **Rods that touch two plates alone never make a ring of five.** -/
theorem pairs_alone {F : List (Rule K)} (only : Width 2 F) (read : (K → Bool) → Fin 5) (d : Nat) :
    ¬ Plays (Meets F) read (ring 5) d := fun T =>
  ring_hole (Nat.le_refl 5) (poor_shrinks (.inr (.inr only)) T)

/-! ### Machines, described move by move -/

/-- The state `t` can be reached from `s` by moves of single plates, and all states on the way belong
to `G`. -/
inductive Reach (G : (K → Bool) → Prop) (s : K → Bool) : (K → Bool) → Prop
  | stay : G s → Reach G s s
  | step {t u} : Reach G s t → OneMove t u → G u → Reach G s u

section Reaches

variable {G G' : (K → Bool) → Prop} {s t u : K → Bool}

theorem Reach.finish (h : Reach G s t) : G t := by cases h <;> assumption

theorem Reach.start (h : Reach G s t) : G s := by
  induction h with
  | stay h => exact h
  | step _ _ _ ih => exact ih

theorem Reach.trans (h : Reach G s t) (h' : Reach G t u) : Reach G s u := by
  induction h' with
  | stay _ => exact h
  | step _ a b ih => exact .step ih a b

theorem Reach.symm (h : Reach G s t) : Reach G t s := by
  induction h with
  | stay h => exact .stay h
  | step h a b ih => exact (Reach.step (.stay b) a.symm h.finish).trans ih

theorem Reach.mono (h : Reach G s t) (sub : ∀ x, G x → G' x) : Reach G' s t := by
  induction h with
  | stay h => exact .stay (sub _ h)
  | step _ a b ih => exact .step ih a (sub _ b)

/-- Maps that take single moves to single moves or to no move keep such walks. -/
theorem Reach.map {G' : (J → Bool) → Prop} (f : (K → Bool) → J → Bool)
    (near : ∀ x y, G x → G y → OneMove x y → f y = f x ∨ OneMove (f x) (f y))
    (sub : ∀ x, G x → G' (f x)) (h : Reach G s t) : Reach G' (f s) (f t) := by
  induction h with
  | stay h => exact .stay (sub _ h)
  | step h a b ih =>
    rcases near _ _ h.finish b a with e | e
    · rw [e]; exact ih
    · exact .step ih e (sub _ b)

end Reaches

/-- A machine with legal states `L` and the reading `read` is the puzzle `Z`. This says the same as
`Plays` in simple steps. Every position is shown. Every move of a plate keeps the shown position or
makes a move of the puzzle. Two states that show the same position are joined by hidden moves. Every
move of the puzzle can be made somewhere. -/
structure Runs (L : (K → Bool) → Prop) (read : (K → Bool) → P) (Z : Puzzle P) : Prop where
  shows : ∀ p, ∃ s, L s ∧ read s = p
  follows : Follows L read Z
  inside : ∀ s t, L s → L t → read s = read t → Reach (fun u => L u ∧ read u = read s) s t
  across : ∀ p q, Z.move p q → ∃ s t, L s ∧ L t ∧ read s = p ∧ read t = q ∧ OneMove s t

section Runs

variable {L : (K → Bool) → Prop} {read : (K → Bool) → P} {Z : Puzzle P} {s t : K → Bool} {k m : Nat}

theorem still_play (h : Play L read s k m t) (zero : k = 0) :
    read t = read s ∧ Reach (fun u => L u ∧ read u = read s) s t := by
  induction h with
  | stay h => exact ⟨rfl, .stay ⟨h, rfl⟩⟩
  | still _ a b c ih =>
    obtain ⟨e, r⟩ := ih zero
    exact ⟨c.trans e, .step r a ⟨b, c.trans e⟩⟩
  | turn _ _ _ _ _ => exact absurd zero (Nat.succ_ne_zero _)

theorem one_turn (h : Play L read s k m t) (one : k = 1) :
    ∃ u v, L u ∧ L v ∧ read u = read s ∧ read v = read t ∧ OneMove u v := by
  induction h with
  | stay _ => exact absurd one (by omega)
  | still _ _ _ c ih =>
    obtain ⟨u, v, hu, hv, e, e', move⟩ := ih one
    exact ⟨u, v, hu, hv, e, e'.trans c.symm, move⟩
  | turn h a b _ _ => exact ⟨_, _, h.finish, b, (still_play h (by omega)).1, rfl, a⟩

/-- Exact solution lengths are all that is needed for this. -/
theorem runs_of_same (shows : ∀ p, ∃ s, L s ∧ read s = p)
    (same : ∀ k s t, L s → L t → ((∃ m, Play L read s k m t) ↔ Z.Route (read s) k (read t))) :
    Runs L read Z where
  shows := shows
  follows s t hs ht move := by
    by_cases e : read s = read t
    · exact Or.inl e
    · cases (same 1 s t hs ht).1 ⟨_, .turn (.stay hs) move ht (Ne.symm e)⟩ with
      | move r h =>
        cases r with
        | stay => exact Or.inr h
  inside s t hs ht e := by
    obtain ⟨m, play⟩ := (same 0 s t hs ht).2 (by rw [e]; exact .stay)
    exact (still_play play rfl).2
  across p q h := by
    obtain ⟨s, hs, es⟩ := shows p
    obtain ⟨t, ht, et⟩ := shows q
    obtain ⟨m, play⟩ := (same 1 s t hs ht).2 (by rw [es, et]; exact .move .stay h)
    obtain ⟨u, v, hu, hv, e, e', move⟩ := one_turn play rfl
    exact ⟨u, v, hu, hv, e.trans es, e'.trans et, move⟩

theorem runs_of_plays {d : Nat} (T : Plays L read Z d) : Runs L read Z :=
  runs_of_same T.shows T.same

theorem play_of_reach {p : P} (h : Reach (fun u => L u ∧ read u = p) s t) :
    ∃ m, Play L read s 0 m t := by
  induction h with
  | stay h => exact ⟨0, .stay h.1⟩
  | step h a b ih =>
    obtain ⟨m, play⟩ := ih
    exact ⟨m + 1, .still play a b.1 (b.2.trans h.finish.2.symm)⟩

/-- For finitely many plates the hidden moves are bounded, so the machine plays the puzzle. -/
theorem plays_of_runs [Listed K] (T : Runs L read Z) : ∃ d, Plays L read Z d := by
  obtain ⟨q, hq⟩ := all_maps (α := K) (β := Bool)
  obtain ⟨d, hd⟩ := common_bound (fun (x : (K → Bool) × (K → Bool)) m => Play L read x.1 0 m x.2)
    (q.bind fun s => q.map fun t => (s, t))
  refine ⟨d + 1, plays_of_cover T.shows T.follows (fun s t hs ht e => ?_) T.across⟩
  exact hd (s, t) (List.mem_bind.2 ⟨s, hq s, List.mem_map.2 ⟨t, hq t, rfl⟩⟩)
    (play_of_reach (T.inside s t hs ht e))

end Runs

/-! ### Free plates that stand for a machine -/

/-- All settings of the plates `J` are legal. Together they stand for the states of `L`. One move of a
free plate is one move in `L` or no move, settings that stand for the same state are joined, and every
move in `L` is made by one move of a free plate. -/
structure Covers (φ : (J → Bool) → K → Bool) (L : (K → Bool) → Prop) : Prop where
  legal : ∀ y, L (φ y)
  near : ∀ y y', OneMove y y' → φ y' = φ y ∨ OneMove (φ y) (φ y')
  inside : ∀ y y', φ y = φ y' → Reach (fun z => φ z = φ y) y y'
  onto : ∀ x, L x → ∃ y, φ y = x
  edges : ∀ x x', L x → L x' → OneMove x x' → ∃ y y', OneMove y y' ∧ φ y = x ∧ φ y' = x'

section Covering

variable {φ : (J → Bool) → K → Bool} {L S : (K → Bool) → Prop}

/-- Walks in `L` can be followed by the free plates. -/
theorem Covers.follow (C : Covers φ L) (sub : ∀ x, S x → L x) {x x' : K → Bool}
    (w : Reach S x x') : ∀ y y', φ y = x → φ y' = x' → Reach (fun z => S (φ z)) y y' := by
  induction w with
  | stay h =>
    intro y y' e e'
    exact (C.inside y y' (e.trans e'.symm)).mono fun z hz => by rw [hz, e]; exact h
  | @step t u w move hu ih =>
    intro y y' e e'
    obtain ⟨z, z', zz, ez, ez'⟩ := C.edges t u (sub _ w.finish) (sub _ hu) move
    refine (Reach.step (ih y z e ez) zz (by rw [ez']; exact hu)).trans ?_
    exact (C.inside z' y' (ez'.trans e'.symm)).mono fun x hx => by rw [hx, ez']; exact hu

/-- Free plates that stand for a machine play the same puzzle. -/
theorem Covers.runs (C : Covers φ L) {read : (K → Bool) → P} {Z : Puzzle P} (T : Runs L read Z) :
    Runs (fun _ => True) (fun y => read (φ y)) Z where
  shows p := by
    obtain ⟨s, hs, e⟩ := T.shows p
    obtain ⟨y, ey⟩ := C.onto s hs
    exact ⟨y, trivial, by rw [ey, e]⟩
  follows y y' _ _ move := by
    rcases C.near y y' move with e | e
    · exact Or.inl (by rw [e])
    · exact T.follows _ _ (C.legal y) (C.legal y') e
  inside y y' _ _ e :=
    (C.follow (fun _ h => h.1) (T.inside _ _ (C.legal y) (C.legal y') e) y y' rfl rfl).mono
      fun _ h => ⟨trivial, h.2⟩
  across p q h := by
    obtain ⟨s, t, hs, ht, es, et, move⟩ := T.across p q h
    obtain ⟨y, y', yy, e, e'⟩ := C.edges s t hs ht move
    exact ⟨y, y', trivial, trivial, by rw [e, es], by rw [e', et], yy⟩

end Covering

/-! ### Three copies and one more plate in place of rods -/

section Fold

/-- Only states in which the plate `a` is at the place `x`. -/
def Half (L : (K → Bool) → Prop) (a : K) (x : Bool) (s : K → Bool) : Prop := L s ∧ s a = x

variable {φ : (J → Bool) → K → Bool} {L : (K → Bool) → Prop} {a : K} {x : Bool}

/-- What the copy number `c` stands for. -/
def part (φ : (J → Bool) → K → Bool) (y : Option (Fin 3 × J) → Bool) (c : Fin 3) : K → Bool :=
  φ (copy y c)

/-- The majority of what the three copies stand for. -/
def most (φ : (J → Bool) → K → Bool) (y : Option (Fin 3 × J) → Bool) : K → Bool :=
  middle (part φ y 0) (part φ y 1) (part φ y 2)

/-- The additional plate is in, and in all three copies the plate `a` could leave its place `x`. -/
def Ready (φ : (J → Bool) → K → Bool) (L : (K → Bool) → Prop) (a : K) (x : Bool)
    (y : Option (Fin 3 × J) → Bool) : Prop := y none = true ∧ ∀ c, L (put (part φ y c) a (!x))

open Classical in
/-- What the larger set of free plates stands for. -/
noncomputable def fold (φ : (J → Bool) → K → Bool) (L : (K → Bool) → Prop) (a : K) (x : Bool)
    (y : Option (Fin 3 × J) → Bool) : K → Bool :=
  if Ready φ L a x y then put (most φ y) a (!x) else most φ y

theorem fold_ready {y : Option (Fin 3 × J) → Bool} (h : Ready φ L a x y) :
    fold φ L a x y = put (most φ y) a (!x) := if_pos h

theorem fold_rest {y : Option (Fin 3 × J) → Bool} (h : ¬ Ready φ L a x y) :
    fold φ L a x y = most φ y := if_neg h

theorem most_at {y : Option (Fin 3 × J) → Bool} {c : Fin 3} {i : K} {v : Bool}
    (h : ∀ c', c' ≠ c → part φ y c' i = v) : most φ y i = v := by
  match c, h with
  | 0, h => exact maj_right (h 1 (by decide)) (h 2 (by decide))
  | 1, h => exact maj_outer (h 0 (by decide)) (h 2 (by decide))
  | 2, h => exact maj_left (h 0 (by decide)) (h 1 (by decide))

theorem most_all {y : Option (Fin 3 × J) → Bool} {i : K} {v : Bool}
    (h : ∀ c, part φ y c i = v) : most φ y i = v := most_at (c := 0) fun c _ => h c

/-- One copy may go over to the majority without changing it. -/
theorem most_keep {y y' : Option (Fin 3 × J) → Bool} {c : Fin 3} {i : K}
    (same : ∀ c', c' ≠ c → part φ y' c' i = part φ y c' i)
    (go : part φ y' c i = part φ y c i ∨ part φ y' c i = most φ y i) :
    most φ y' i = most φ y i := by
  have all : ∀ c', part φ y' c' i = part φ y c' i ∨ part φ y' c' i = most φ y i := fun c' => by
    by_cases h : c' = c
    · rw [h]; exact go
    · exact Or.inl (same c' h)
  exact maj_mix (all 0) (all 1) (all 2)

variable (C : Covers φ (Half L a x)) (closed : Closed L) (low : ∀ s, L s → L (put s a x))

theorem put_middle (s t u : K → Bool) (v : Bool) :
    middle (put s a v) (put t a v) (put u a v) = put (middle s t u) a v := by
  funext i
  show maj (put s a v i) (put t a v i) (put u a v i) = _
  by_cases h : i = a
  · rw [h, put_at, put_at, put_at, put_at]; exact maj_left rfl rfl
  · rw [put_ne _ _ h, put_ne _ _ h, put_ne _ _ h, put_ne _ _ h]; rfl

include closed in
/-- If a copy gives up the readiness by one move, then the majority stays. -/
theorem wall {s s' w : K → Bool} (hs' : Half L a x s') {i : K} (ne : s' i ≠ s i)
    (rest : ∀ j, j ≠ i → s' j = s j) (hs : L (put s a (!x))) (hw : L (put w a (!x)))
    (bad : ¬ L (put s' a (!x))) (ia : i ≠ a) : w i = s i := by
  refine Classical.byContradiction fun h => bad ?_
  have wi : w i = s' i := by revert ne h; cases w i <;> cases s i <;> cases s' i <;> simp
  have e : put s' a (!x) = middle s' (put s a (!x)) (put w a (!x)) := by
    funext j
    by_cases ja : j = a
    · rw [ja, put_at]
      exact (maj_right (put_at _ _ _) (put_at _ _ _)).symm
    · rw [put_ne _ _ ja]
      by_cases ji : j = i
      · rw [ji]
        exact (maj_outer rfl ((put_ne _ _ ia).trans wi)).symm
      · exact (maj_left rfl ((put_ne _ _ ja).trans (rest j ji).symm)).symm
  rw [e]
  exact closed _ _ _ hs'.1 hs hw

section
include C

theorem part_half (y : Option (Fin 3 × J) → Bool) (c : Fin 3) : Half L a x (part φ y c) :=
  C.legal _

theorem most_mark (y : Option (Fin 3 × J) → Bool) : most φ y a = x :=
  most_all fun c => (part_half C y c).2

theorem most_near {y y' : Option (Fin 3 × J) → Bool} (move : OneMove y y') :
    most φ y' = most φ y ∨ OneMove (most φ y) (most φ y') := by
  obtain ⟨z, _, rest⟩ := move
  cases z with
  | none =>
    have e : ∀ c, copy y' c = copy y c := fun c => funext fun j => rest _ (by simp)
    unfold most part
    rw [e, e, e]
    exact Or.inl rfl
  | some z =>
    obtain ⟨c, j⟩ := z
    have e : ∀ c', c' ≠ c → part φ y' c' = part φ y c' := fun c' hc => by
      unfold part
      exact congrArg φ (funext fun j' =>
        rest _ fun e => hc (congrArg Prod.fst (Option.some.inj e)))
    have step : part φ y' c = part φ y c ∨ OneMove (part φ y c) (part φ y' c) := by
      by_cases q : copy y' c = copy y c
      · unfold part; rw [q]; exact Or.inl rfl
      · refine C.near _ _ ⟨j, fun e' => q (funext fun j' => ?_), fun j' hj => ?_⟩
        · by_cases hj : j' = j
          · rw [hj]; exact e'
          · exact rest _ (by simpa using fun e => hj e)
        · exact rest _ (by simpa using fun e => hj e)
    have keep : ∀ k, part φ y' c k = part φ y c k → most φ y' k = most φ y k := fun k h =>
      most_keep (c := c) (fun c' hc => by rw [e c' hc]) (Or.inl h)
    rcases step with q | ⟨i, _, rest'⟩
    · exact Or.inl (funext fun k => keep k (by rw [q]))
    · by_cases h : most φ y' i = most φ y i
      · refine Or.inl (funext fun k => ?_)
        by_cases ki : k = i
        · rw [ki, h]
        · exact keep k (rest' k ki)
      · exact Or.inr ⟨i, h, fun k hk => keep k (rest' k hk)⟩

include closed

theorem fold_legal (y : Option (Fin 3 × J) → Bool) : L (fold φ L a x y) := by
  by_cases h : Ready φ L a x y
  · rw [fold_ready h]
    have e := put_middle (a := a) (part φ y 0) (part φ y 1) (part φ y 2) (!x)
    unfold most
    rw [← e]
    exact closed _ _ _ (h.2 0) (h.2 1) (h.2 2)
  · rw [fold_rest h]
    exact closed _ _ _ (part_half C y 0).1 (part_half C y 1).1 (part_half C y 2).1

/-- One move of a free plate is one move in `L` or no move, first when readiness is lost. -/
theorem fold_lost {y y' : Option (Fin 3 × J) → Bool} (move : OneMove y y')
    (h : Ready φ L a x y) (h' : ¬ Ready φ L a x y') : OneMove (fold φ L a x y) (fold φ L a x y') := by
  have same : most φ y' = most φ y := by
    obtain ⟨z, _, rest⟩ := move
    cases z with
    | none =>
      have e : ∀ c, copy y' c = copy y c := fun c => funext fun j => rest _ (by simp)
      unfold most part
      rw [e, e, e]
    | some z =>
      obtain ⟨c, j⟩ := z
      have e : ∀ c', c' ≠ c → copy y' c' = copy y c' := fun c' hc => funext fun j' =>
        rest _ fun e => hc (congrArg Prod.fst (Option.some.inj e))
      have top : y' none = y none := rest _ (by simp)
      have ready : ∀ c', c' ≠ c → L (put (part φ y' c') a (!x)) := fun c' hc => by
        unfold part
        rw [e c' hc]
        exact h.2 c'
      have bad : ¬ L (put (part φ y' c) a (!x)) := fun good => h' ⟨top.trans h.1, fun c' => by
        by_cases hc : c' = c
        · rw [hc]; exact good
        · exact ready c' hc⟩
      have step : part φ y' c = part φ y c ∨ OneMove (part φ y c) (part φ y' c) := by
        by_cases q : copy y' c = copy y c
        · unfold part; rw [q]; exact Or.inl rfl
        · refine C.near _ _ ⟨j, fun e' => q (funext fun j' => ?_), fun j' hj => ?_⟩
          · by_cases hj : j' = j
            · rw [hj]; exact e'
            · exact rest _ (by simpa using fun e => hj e)
          · exact rest _ (by simpa using fun e => hj e)
      rcases step with q | ⟨i, ne, rest'⟩
      · rw [q] at bad
        exact absurd (h.2 c) bad
      · have ia : i ≠ a := fun e => ne (by
          rw [e, (part_half C y' c).2, (part_half C y c).2])
        funext k
        by_cases ki : k = i
        · subst ki
          have w : ∀ c', c' ≠ c → part φ y c' k = part φ y c k := fun c' _ =>
            wall closed (part_half C y' c) ne rest' (h.2 c) (h.2 c') bad ia
          have w' : ∀ c', c' ≠ c → part φ y' c' k = part φ y c k := fun c' hc => by
            have := w c' hc
            unfold part at this ⊢
            rw [e c' hc]
            exact this
          rw [most_at w, most_at w']
        · refine most_keep (c := c) (fun c' hc => ?_) (Or.inl (rest' k ki))
          unfold part
          rw [e c' hc]
  rw [fold_ready h, fold_rest h', same]
  refine ⟨a, ?_, fun j hj => (put_ne _ _ hj).symm⟩
  rw [put_at, most_mark C]
  cases x <;> simp

theorem fold_near {y y' : Option (Fin 3 × J) → Bool} (move : OneMove y y') :
    fold φ L a x y' = fold φ L a x y ∨ OneMove (fold φ L a x y) (fold φ L a x y') := by
  by_cases h : Ready φ L a x y
  · by_cases h' : Ready φ L a x y'
    · rw [fold_ready h, fold_ready h']
      rcases most_near C move with e | ⟨i, ne, rest⟩
      · exact Or.inl (by rw [e])
      · by_cases ia : i = a
        · exact absurd (by rw [ia, most_mark C, most_mark C]) ne
        · refine Or.inr ⟨i, by rw [put_ne _ _ ia, put_ne _ _ ia]; exact ne, fun j hj => ?_⟩
          by_cases ja : j = a
          · rw [ja, put_at, put_at]
          · rw [put_ne _ _ ja, put_ne _ _ ja, rest j hj]
    · exact Or.inr (fold_lost C closed move h h')
  · by_cases h' : Ready φ L a x y'
    · exact Or.inr (fold_lost C closed move.symm h' h).symm
    · rw [fold_rest h, fold_rest h']
      exact most_near C move

end

/-- When a set of free plates stands for the state `s`. -/
theorem fold_eq {y : Option (Fin 3 × J) → Bool} {s : K → Bool}
    (top : s a ≠ x → y none = true) (off : s a = x → y none = false)
    (mid : most φ y = put s a x) (all : s a ≠ x → ∀ c, L (put (part φ y c) a (!x))) :
    fold φ L a x y = s := by
  by_cases h : s a = x
  · rw [fold_rest (fun r => absurd (r.1.symm.trans (off h)) (by simp)), mid, ← h, put_self]
  · rw [fold_ready ⟨top h, all h⟩, mid, put_put]
    have e : (!x) = s a := by revert h; cases s a <;> cases x <;> simp
    rw [e, put_self]

include C in
theorem fold_mid {y : Option (Fin 3 × J) → Bool} {s : K → Bool} (h : fold φ L a x y = s) :
    most φ y = put s a x ∧ (Ready φ L a x y ↔ s a ≠ x) := by
  have back : ∀ v, put (put (most φ y) a v) a x = most φ y := fun v => by
    rw [put_put]
    have := put_self (most φ y) a
    rwa [most_mark C] at this
  by_cases r : Ready φ L a x y
  · rw [fold_ready r] at h
    subst h
    exact ⟨(back _).symm, fun _ => by rw [put_at]; cases x <;> simp, fun _ => r⟩
  · rw [fold_rest r] at h
    subst h
    have e := put_self (most φ y) a
    rw [most_mark C] at e
    exact ⟨e.symm, fun h => absurd h r, fun h => absurd (most_mark C y) h⟩

/-- Copy number `c` is replaced by `z`. -/
def swap (y : Option (Fin 3 × J) → Bool) (c : Fin 3) (z : J → Bool) : Option (Fin 3 × J) → Bool
  | none => y none
  | some (d, j) => if d = c then z j else y (some (d, j))

theorem copy_swap (y : Option (Fin 3 × J) → Bool) (c : Fin 3) (z : J → Bool) :
    copy (swap y c z) c = z := funext fun _ => if_pos rfl

theorem copy_swap_ne (y : Option (Fin 3 × J) → Bool) {c d : Fin 3} (z : J → Bool) (h : d ≠ c) :
    copy (swap y c z) d = copy y d := funext fun _ => if_neg h

theorem swap_move (y : Option (Fin 3 × J) → Bool) (c : Fin 3) {z z' : J → Bool}
    (h : OneMove z z') : OneMove (swap y c z) (swap y c z') := by
  obtain ⟨j, ne, rest⟩ := h
  refine ⟨some (c, j), ?_, fun w hw => ?_⟩
  · show (if c = c then z' j else _) ≠ if c = c then z j else _
    rw [if_pos rfl, if_pos rfl]; exact ne
  · match w with
    | none => rfl
    | some (d, j') =>
      show (if d = c then z' j' else _) = if d = c then z j' else _
      by_cases hd : d = c
      · rw [if_pos hd, if_pos hd]
        exact rest j' fun e => hw (by rw [hd, e])
      · rw [if_neg hd, if_neg hd]

/-- Any two states of `L` are joined by a walk in `L` that changes only plates on which they
differ. -/
def Straight (L : (K → Bool) → Prop) : Prop := ∀ s t, L s → L t →
  Reach (fun u => L u ∧ ∀ i, u i = s i ∨ u i = t i) s t

include C closed in
/-- One copy can walk over to the state `put s a x` without any effect. -/
theorem settle_copy (straight : Straight (Half L a x)) {y : Option (Fin 3 × J) → Bool}
    {s : K → Bool} (h : fold φ L a x y = s) (hs : Half L a x (put s a x))
    (up : s a ≠ x → L (put s a (!x))) (top : y none = decide (s a ≠ x)) (c : Fin 3) {z : J → Bool}
    (hz : φ z = put s a x) :
    Reach (fun w => fold φ L a x w = s) y (swap y c z) ∧ (swap y c z) none = decide (s a ≠ x) := by
  refine ⟨?_, top⟩
  obtain ⟨mid, ready⟩ := fold_mid C h
  have start : swap y c (copy y c) = y := by
    funext w
    match w with
    | none => rfl
    | some (d, j) =>
      show (if d = c then y (some (c, j)) else y (some (d, j))) = _
      by_cases hd : d = c
      · rw [if_pos hd, hd]
      · rw [if_neg hd]
  -- Along the walk nothing changes.
  have good : ∀ w : J → Bool, (Half L a x (φ w) ∧
      ∀ i, φ w i = part φ y c i ∨ φ w i = put s a x i) → fold φ L a x (swap y c w) = s := by
    intro w ⟨hw, between⟩
    have at_c : part φ (swap y c w) c = φ w := by unfold part; rw [copy_swap]
    have at_d : ∀ d, d ≠ c → part φ (swap y c w) d = part φ y d := fun d hd => by
      unfold part; rw [copy_swap_ne _ _ hd]
    refine fold_eq (fun ne => by show y none = true; rw [top]; exact decide_eq_true ne)
      (fun e => by show y none = false; rw [top]; exact decide_eq_false (fun n => n e)) ?_ ?_
    · rw [← mid]
      refine funext fun i => most_keep (c := c) (fun d hd => by rw [at_d d hd]) ?_
      rw [at_c, mid]
      exact between i
    · intro ne d
      have r := ready.2 ne
      by_cases hd : d = c
      · rw [hd, at_c]
        have e : put (φ w) a (!x) =
            middle (φ w) (put (part φ y c) a (!x)) (put s a (!x)) := by
          funext i
          by_cases ia : i = a
          · rw [ia, put_at]; exact (maj_right (put_at _ _ _) (put_at _ _ _)).symm
          · show put (φ w) a (!x) i = maj _ (put (part φ y c) a (!x) i) (put s a (!x) i)
            rw [put_ne _ _ ia, put_ne _ _ ia, put_ne _ _ ia]
            have b := between i
            rw [put_ne _ _ ia] at b
            rcases b with b | b
            · exact (maj_left rfl b.symm).symm
            · exact (maj_outer rfl b.symm).symm
        rw [e]
        exact closed _ _ _ hw.1 (r.2 c) (up ne)
      · rw [at_d d hd]
        exact r.2 d
  have walk := C.follow (S := fun u => Half L a x u ∧
    ∀ i, u i = part φ y c i ∨ u i = put s a x i) (fun _ h => h.1)
    (straight _ _ (part_half C y c) hs) (copy y c) z rfl hz
  have := walk.map (G' := fun w => fold φ L a x w = s) (swap y c)
    (fun _ _ _ _ m => Or.inr (swap_move y c m)) good
  rwa [start] at this

include C closed low in
/-- **One plate that is not held by others can be replaced by free plates.** -/
theorem fold_covers (straight : Straight (Half L a x)) : Covers (fold φ L a x) L := by
  have half : ∀ {s}, L s → Half L a x (put s a x) := fun h => ⟨low _ h, put_at _ _ _⟩
  have up : ∀ {s : K → Bool}, L s → s a ≠ x → L (put s a (!x)) := fun {s} h ne => by
    have e : (!x) = s a := by revert ne; cases s a <;> cases x <;> simp
    rw [e, put_self]; exact h
  -- All copies stand for the same state.
  have three : ∀ (s : K → Bool) (z : J → Bool), L s → φ z = put s a x →
      fold φ L a x (lift (decide (s a ≠ x)) z) = s := by
    intro s z hs hz
    have p : ∀ c, part φ (lift (decide (s a ≠ x)) z) c = put s a x := fun _ => hz
    refine fold_eq (fun ne => decide_eq_true ne) (fun e => decide_eq_false fun n => n e)
      (funext fun i => most_all fun c => by rw [p]) fun ne c => ?_
    rw [p, put_put]
    exact up hs ne
  have norm : ∀ (y : Option (Fin 3 × J) → Bool) (s : K → Bool) (z : J → Bool),
      fold φ L a x y = s → φ z = put s a x →
      Reach (fun w => fold φ L a x w = s) y (lift (decide (s a ≠ x)) z) := by
    intro y s z h hz
    have hs : L s := h ▸ fold_legal C closed y
    -- First the additional plate goes out if it is not needed.
    have first : ∃ y', Reach (fun w => fold φ L a x w = s) y y' ∧
        y' none = decide (s a ≠ x) := by
      by_cases top : y none = decide (s a ≠ x)
      · exact ⟨y, .stay h, top⟩
      · obtain ⟨mid, ready⟩ := fold_mid C h
        have e : s a = x := Classical.byContradiction fun ne => top (by
          rw [(ready.2 ne).1]; exact (decide_eq_true ne).symm)
        have off : decide (s a ≠ x) = false := decide_eq_false fun n => n e
        let y' : Option (Fin 3 × J) → Bool := fun w => match w with
          | none => false
          | some w => y (some w)
        refine ⟨y', .step (.stay h) ⟨none, ?_, fun w hw => ?_⟩ ?_, off.symm⟩
        · show false ≠ y none
          rw [off] at top
          exact fun e => top e.symm
        · match w with
          | none => exact absurd rfl hw
          | some _ => rfl
        · exact fold_eq (fun n => absurd e n) (fun _ => rfl) mid fun n => absurd e n
    obtain ⟨y0, r0, t0⟩ := first
    obtain ⟨r1, t1⟩ := settle_copy C closed straight r0.finish (half hs) (up hs) t0 0 hz
    obtain ⟨r2, t2⟩ := settle_copy C closed straight r1.finish (half hs) (up hs) t1 1 hz
    obtain ⟨r3, t3⟩ := settle_copy C closed straight r2.finish (half hs) (up hs) t2 2 hz
    have e : swap (swap (swap y0 0 z) 1 z) 2 z = lift (decide (s a ≠ x)) z := by
      funext w
      match w with
      | none => exact t3
      | some (⟨0, _⟩, _) => rfl
      | some (⟨1, _⟩, _) => rfl
      | some (⟨2, _⟩, _) => rfl
    rw [e] at r3
    exact ((r0.trans r1).trans r2).trans r3
  refine ⟨fold_legal C closed, fun y y' move => fold_near C closed move, ?_, ?_, ?_⟩
  · intro y y' e
    obtain ⟨z, hz⟩ := C.onto _ (half (fold_legal C closed y))
    have r' := norm y' (fold φ L a x y) z e.symm hz
    exact (norm y _ z rfl hz).trans r'.symm
  · intro s hs
    obtain ⟨z, hz⟩ := C.onto _ (half hs)
    exact ⟨_, three s z hs hz⟩
  · intro s s' hs hs' ⟨i, ne, rest⟩
    by_cases ia : i = a
    · subst ia
      have e : put s' i x = put s i x := by
        funext j
        by_cases h : j = i
        · rw [h, put_at, put_at]
        · rw [put_ne _ _ h, put_ne _ _ h, rest j h]
      obtain ⟨z, hz⟩ := C.onto _ (half hs)
      refine ⟨_, _, ⟨none, ?_, fun w hw => ?_⟩, three s z hs hz, three s' z hs' (hz.trans e.symm)⟩
      · show decide (s' i ≠ x) ≠ decide (s i ≠ x)
        revert ne; cases s i <;> cases s' i <;> cases x <;> simp
      · match w with
        | none => exact absurd rfl hw
        | some _ => rfl
    · have sa : s' a = s a := rest a (Ne.symm ia)
      have move : OneMove (put s a x) (put s' a x) := by
        refine ⟨i, by rw [put_ne _ _ ia, put_ne _ _ ia]; exact ne, fun j hj => ?_⟩
        by_cases ja : j = a
        · rw [ja, put_at, put_at]
        · rw [put_ne _ _ ja, put_ne _ _ ja, rest j hj]
      obtain ⟨z, z', zz, hz, hz'⟩ := C.edges _ _ (half hs) (half hs') move
      -- One copy is ahead, one is behind and the third one moves.
      let y : Option (Fin 3 × J) → Bool := swap (lift (decide (s a ≠ x)) z) 2 z'
      have p0 : ∀ w, part φ (swap y 1 w) 0 = put s a x := fun _ => hz
      have p1 : ∀ w, part φ (swap y 1 w) 1 = φ w := fun w => by unfold part; rw [copy_swap]
      have p2 : ∀ w, part φ (swap y 1 w) 2 = put s' a x := fun _ => hz'
      have ready : ∀ w, (φ w = put s a x ∨ φ w = put s' a x) → s a ≠ x →
          ∀ c, L (put (part φ (swap y 1 w) c) a (!x)) := by
        intro w hw n c
        have r : L (put (put s a x) a (!x)) := by rw [put_put]; exact up hs n
        have r' : L (put (put s' a x) a (!x)) := by rw [put_put]; exact up hs' (sa ▸ n)
        match c with
        | 0 => rw [p0]; exact r
        | 1 =>
          rw [p1]
          rcases hw with h | h
          · rw [h]; exact r
          · rw [h]; exact r'
        | 2 => rw [p2]; exact r'
      refine ⟨swap y 1 z, swap y 1 z', swap_move y 1 zz, ?_, ?_⟩
      · refine fold_eq (fun n => decide_eq_true n) (fun e => decide_eq_false fun n => n e) ?_
          (ready z (Or.inl hz))
        unfold most
        rw [p0, p1, p2, hz]
        exact funext fun _ => maj_left rfl rfl
      · refine fold_eq (fun n => decide_eq_true (sa ▸ n))
          (fun e => decide_eq_false fun n => n (sa.symm.trans e)) ?_
          (fun n => ready z' (Or.inr hz') (sa ▸ n))
        unfold most
        rw [p0, p1, p2, hz']
        exact funext fun _ => maj_right rfl rfl

end Fold

/-! ### Puzzles that need no rods -/

section NoRods

variable {L : (K → Bool) → Prop}

/-- If the legal states are closed under majority and joined, then every two of them are joined
straight. -/
theorem straight_of_joined (closed : Closed L) (joined : ∀ s t, L s → L t → Reach L s t) :
    Straight L := by
  intro s t hs ht
  have near : ∀ x y, OneMove x y →
      middle s y t = middle s x t ∨ OneMove (middle s x t) (middle s y t) := by
    intro x y ⟨i, _, rest⟩
    have keep : ∀ j, j ≠ i → middle s y t j = middle s x t j := fun j hj => by
      show maj _ (y j) _ = maj _ (x j) _
      rw [rest j hj]
    by_cases h : middle s y t i = middle s x t i
    · refine Or.inl (funext fun j => ?_)
      by_cases ji : j = i
      · rw [ji, h]
      · exact keep j ji
    · exact Or.inr ⟨i, h, keep⟩
  have walk := (joined s t hs ht).map (G' := fun u => L u ∧ ∀ i, u i = s i ∨ u i = t i)
    (fun x => middle s x t) (fun x y _ _ m => near x y m) fun x hx =>
      ⟨closed _ _ _ hs hx ht, fun i => by
        show maj (s i) (x i) (t i) = s i ∨ maj (s i) (x i) (t i) = t i
        cases s i <;> cases x i <;> cases t i <;> decide⟩
  have e : middle s s t = s := middle_same s t
  have e' : middle s t t = t := middle_end s t
  simp only [e, e'] at walk
  exact walk

theorem straight_half {a : K} {x : Bool} (straight : Straight L) : Straight (Half L a x) := by
  intro s t hs ht
  refine (straight s t hs.1 ht.1).mono fun u hu => ⟨⟨hu.1, ?_⟩, hu.2⟩
  rcases hu.2 a with h | h
  · rw [h, hs.2]
  · rw [h, ht.2]

theorem closed_half {a : K} {x : Bool} (closed : Closed L) : Closed (Half L a x) :=
  fun _ _ _ hs ht hu => ⟨closed _ _ _ hs.1 ht.1 hu.1, maj_left hs.2 ht.2⟩

/-- A finite list has a member that no other member of the list goes strictly beyond. -/
theorem top_exists (R : K → K → Prop) (refl : ∀ a, R a a) (trans : ∀ a b c, R a b → R b c → R a c) :
    ∀ D : List K, D ≠ [] → ∃ a, a ∈ D ∧ ∀ j, j ∈ D → R a j → R j a
  | [], h => absurd rfl h
  | [d], _ => ⟨d, List.mem_cons_self _ _, fun j hj _ => by
      rw [List.mem_singleton.1 hj]; exact refl d⟩
  | d :: d' :: D, _ => by
    obtain ⟨a, ha, top⟩ := top_exists R refl trans (d' :: D) (by simp)
    by_cases h : R a d
    · refine ⟨d, List.mem_cons_self _ _, fun j hj dj => ?_⟩
      rcases List.mem_cons.1 hj with e | e
      · rw [e]; exact refl d
      · exact trans _ _ _ (top j e (trans _ _ _ h dj)) h
    · refine ⟨a, List.mem_cons_of_mem _ ha, fun j hj aj => ?_⟩
      rcases List.mem_cons.1 hj with e | e
      · exact absurd (e ▸ aj) h
      · exact top j e aj

open Classical in
theorem without_length {D : List K} {a : K} {n : Nat} (ha : a ∈ D) (h : D.length ≤ n + 1) :
    (D.filter fun j => decide (j ≠ a)).length ≤ n := by
  have := (List.length_filter_lt_length_iff_exists D (p := fun j => decide (j ≠ a))).2
    ⟨a, ha, by simp⟩
  omega

open Classical in
/-- **Free plates stand for every joined set that is closed under majority.** The list `D` contains all
plates that are not always where they are in the state `e`. -/
theorem covered [Listed K] : ∀ (n : Nat) (D : List K) {L : (K → Bool) → Prop}, D.length ≤ n →
    Closed L → Straight L → ∀ e, L e → (∀ s, L s → ∀ i, ¬ i ∈ D → s i = e i) →
    ∃ (J : Type) (_ : Listed J) (φ : (J → Bool) → K → Bool), Covers φ L := by
  intro n
  induction n with
  | zero =>
    intro D L hn _ _ e he out
    have nil : D = [] := List.length_eq_zero.1 (Nat.le_zero.1 hn)
    subst nil
    have only : ∀ s, L s → s = e := fun s hs => funext fun i => out s hs i (List.not_mem_nil _)
    refine ⟨Fin 0, inferInstance, fun _ => e, fun _ => he, fun _ _ _ => Or.inl rfl,
      fun y y' _ => ?_, fun x hx => ⟨fun j => j.elim0, (only x hx).symm⟩, fun x x' hx hx' h => ?_⟩
    · have same : y = y' := funext fun j => j.elim0
      rw [same]
      exact .stay rfl
    · obtain ⟨i, ne, _⟩ := h
      rw [only x hx, only x' hx'] at ne
      exact absurd rfl ne
  | succ n ih =>
    intro D L hn closed straight e he out
    by_cases idle : ∃ j, j ∈ D ∧ ∀ s, L s → s j = e j
    · -- This plate never moves.
      obtain ⟨j, hj, still⟩ := idle
      refine ih (D.filter fun i => decide (i ≠ j)) (without_length hj hn) closed straight e he ?_
      intro s hs i hi
      by_cases ij : i = j
      · rw [ij]; exact still s hs
      · exact out s hs i fun h => hi (List.mem_filter.2 ⟨h, decide_eq_true ij⟩)
    · by_cases nil : D = []
      · exact ih D (by rw [nil]; exact Nat.zero_le _) closed straight e he out
      · -- Choose a plate `a` that no other plate needs.
        obtain ⟨a, ha, top⟩ := top_exists
          (fun a j => ∀ s, L s → s j ≠ e j → s a ≠ e a) (fun _ _ _ h => h)
          (fun _ _ _ h h' s hs c => h s hs (h' s hs c)) D nil
        have alone : ∀ j, j ∈ D → j ≠ a → ∃ w, L w ∧ w j ≠ e j ∧ w a = e a := by
          intro j hj ja
          refine Classical.byContradiction fun none => ?_
          have need : ∀ s, L s → s j ≠ e j → s a ≠ e a := fun s hs c c' => none ⟨s, hs, c, c'⟩
          have need' := top j hj need
          -- Then `a` and `j` would only move together.
          refine idle ⟨a, ha, fun s hs => ?_⟩
          have walk : Reach L e s := (straight e s he hs).mono fun _ hu => hu.1
          clear hs
          induction walk with
          | stay _ => rfl
          | @step t u w move hu ta =>
            refine Classical.byContradiction fun ua => ?_
            have uj := need' u hu ua
            have tj : t j = e j := Classical.byContradiction fun c => need t w.finish c ta
            obtain ⟨i, _, rest⟩ := move
            have ai : a = i := Classical.byContradiction fun c => ua ((rest a c).trans ta)
            have ji : j = i := Classical.byContradiction fun c => uj ((rest j c).trans tj)
            exact ja (ji.trans ai.symm)
        have low : ∀ s, L s → L (put s a (e a)) := by
          intro s hs
          have pair : ∀ j, ∃ t, L t ∧ t a = put s a (e a) a ∧ t j = put s a (e a) j := by
            intro j
            rw [put_at]
            by_cases ja : j = a
            · rw [ja, put_at]; exact ⟨e, he, rfl, rfl⟩
            · rw [put_ne _ _ ja]
              by_cases sj : s j = e j
              · exact ⟨e, he, rfl, sj.symm⟩
              · obtain ⟨w, hw, wj, wa⟩ := alone j
                  (Classical.byContradiction fun c => sj (out s hs j c)) ja
                exact ⟨w, hw, wa, other_bit wj sj⟩
          obtain ⟨t, ht, same⟩ := agree_on_list closed (s := put s a (e a)) ⟨e, he⟩ (fun i j => by
            by_cases ia : i = a
            · rw [ia]; exact pair j
            · by_cases ja : j = a
              · rw [ja]
                obtain ⟨t, ht, h1, h2⟩ := pair i
                exact ⟨t, ht, h2, h1⟩
              · exact ⟨s, hs, (put_ne _ _ ia).symm, (put_ne _ _ ja).symm⟩)
            _ Listed.all (Nat.le_refl _)
          have eq : t = put s a (e a) := funext fun i => same i (Listed.complete i)
          rw [← eq]
          exact ht
        obtain ⟨J, lj, φ, C⟩ := ih (D.filter fun i => decide (i ≠ a)) (without_length ha hn)
          (closed_half (a := a) (x := e a) closed) (straight_half straight) e ⟨he, rfl⟩
          fun s hs i hi => by
            by_cases ia : i = a
            · rw [ia]; exact hs.2
            · exact out s hs.1 i fun h => hi (List.mem_filter.2 ⟨h, decide_eq_true ia⟩)
        letI := lj
        exact ⟨Option (Fin 3 × J), inferInstance, _,
          fold_covers C closed low (straight_half straight)⟩

end NoRods

/-- The puzzle is in one piece. Every position can be reached from every other one. -/
def OnePiece (Z : Puzzle P) : Prop := ∀ p q, ∃ k, Z.Route p k q

/-- **Plates without any rods.** Take a finite puzzle in one piece whose moves are reversible. If
every round trip shrinks, then finitely many plates that slide freely play this puzzle. All the work
is done by the reading. -/
theorem free_plates [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable) (shrinks : Shrinks Z)
    (one : OnePiece Z) : ∃ (J : Type) (_ : Listed J) (read : (J → Bool) → P) (d : Nat),
      Plays (Meets ([] : List (Rule J))) read Z d := by
  obtain ⟨K, lk, F, read, d, two, plays⟩ := (two_piece_iff P start Z).2 ⟨undo, shrinks⟩
  letI := lk
  have closed := closed_of_width two
  have joined : ∀ s t, Meets F s → Meets F t → Reach (Meets F) s t := by
    intro s t hs ht
    obtain ⟨k, route⟩ := one (read s) (read t)
    obtain ⟨m, play⟩ := (plays.same k s t hs ht).2 route
    clear route ht
    induction play with
    | stay h => exact .stay h
    | still _ a b _ ih => exact .step ih a b
    | turn _ a b _ ih => exact .step ih a b
  obtain ⟨e, he, _⟩ := plays.shows start
  obtain ⟨J, lj, φ, C⟩ := covered _ Listed.all (Nat.le_refl _) closed
    (straight_of_joined closed joined) e he fun s _ i hi => absurd (Listed.complete i) hi
  letI := lj
  have all : (fun _ : J → Bool => True) = Meets ([] : List (Rule J)) :=
    funext fun _ => propext ⟨fun _ => meets_nil, fun _ => trivial⟩
  have runs := C.runs (runs_of_plays plays)
  rw [all] at runs
  obtain ⟨d', plays'⟩ := plays_of_runs runs
  exact ⟨J, lj, _, d', plays'⟩

/-- A puzzle that is played by free plates is in one piece. -/
theorem one_piece_of_free [Listed J] {read : (J → Bool) → P} {Z : Puzzle P} {d : Nat}
    (T : Plays (Meets ([] : List (Rule J))) read Z d) : OnePiece Z := by
  intro p q
  obtain ⟨s, hs, es⟩ := T.shows p
  obtain ⟨t, ht, et⟩ := T.shows q
  have go : ∀ (l : List J) (t : J → Bool), (∀ i, ¬ i ∈ l → t i = s i) →
      ∃ k m, Play (Meets ([] : List (Rule J))) read s k m t := by
    intro l
    induction l with
    | nil =>
      intro t same
      have e : t = s := funext fun i => same i (List.not_mem_nil _)
      rw [e]
      exact ⟨0, 0, .stay hs⟩
    | cons i l ih =>
      intro t same
      obtain ⟨k, m, play⟩ := ih (put t i (s i)) fun j hj => by
        by_cases ji : j = i
        · rw [ji, put_at]
        · rw [put_ne _ _ ji]
          exact same j fun h => (List.mem_cons.1 h).elim ji hj
      by_cases e : t i = s i
      · rw [← e, put_self] at play
        exact ⟨k, m, play⟩
      · have move : OneMove (put t i (s i)) t :=
          ⟨i, by rw [put_at]; exact e, fun j hj => (put_ne _ _ hj).symm⟩
        by_cases r : read t = read (put t i (s i))
        · exact ⟨k, m + 1, .still play move meets_nil r⟩
        · exact ⟨k + 1, m + 1, .turn play move meets_nil r⟩
  obtain ⟨k, m, play⟩ := go Listed.all t fun i hi => absurd (Listed.complete i) hi
  exact ⟨k, by rw [← es, ← et]; exact (T.same k s t hs ht).1 ⟨m, play⟩⟩

/-- **Which puzzles need no rods?** A finite puzzle can be played by free plates without any rods if and
only if its moves are reversible, it is in one piece, and every round trip shrinks. -/
theorem no_rods_iff (P : Type) [Listed P] (start : P) (Z : Puzzle P) :
    (∃ (J : Type) (_ : Listed J) (read : (J → Bool) → P) (d : Nat),
      Plays (Meets ([] : List (Rule J))) read Z d) ↔ Z.Undoable ∧ OnePiece Z ∧ Shrinks Z := by
  constructor
  · intro ⟨_, _, _, _, T⟩
    exact ⟨undoable_of_plays T, one_piece_of_free T,
      poor_shrinks (.inl fun _ h => absurd h (List.not_mem_nil _)) T⟩
  · intro ⟨undo, one, shrinks⟩
    exact free_plates start undo shrinks one

/-! ### Kits of rods -/

/-- How many wishes of the rule are for a plate that is in. -/
def ins (c : Rule I) : Nat := (c.filter fun l => l.2).length

/-- How many wishes of the rule are for a plate that is out. -/
def outs (c : Rule I) : Nat := (c.filter fun l => !l.2).length

theorem ins_outs : ∀ c : Rule I, ins c + outs c = c.length
  | [] => rfl
  | (i, b) :: c => by
    have h := ins_outs c
    unfold ins outs at h ⊢
    cases b <;> simp only [List.filter_cons, Bool.not_true, Bool.not_false, if_true,
      Bool.false_eq_true, if_false, List.length_cons] <;> omega

/-- A kit says which kinds of rods we have. `S p q` means that there are rods with `p` wishes for
plates that are in and `q` wishes for plates that are out. Such a rod allows a state when at least
one of its wishes is met. We may take as many rods of each kind as we like. A wish may also be wasted
on the wall or on a plate that is named already. So a rule can be made from the kit when its wishes
are not more than those of some kind. -/
def Made (S : Nat → Nat → Prop) (F : List (Rule I)) : Prop :=
  ∀ c, c ∈ F → ∃ p q, S p q ∧ ins c ≤ p ∧ outs c ≤ q

/-- The kit makes the puzzle. Finitely many plates and rods of the kit, with a suitable reading, play
it with exact solution lengths. -/
def Makes (S : Nat → Nat → Prop) (Z : Puzzle P) : Prop :=
  ∃ (K : Type) (_ : Listed K) (F : List (Rule K)) (read : (K → Bool) → P) (d : Nat),
    Made S F ∧ Plays (Meets F) read Z d

/-- A rod with two wishes for in, a rod with two wishes for out, and a rod with three wishes. One rod
may do two or three of these jobs. -/
def Strong (S : Nat → Nat → Prop) : Prop :=
  (∃ p q, S p q ∧ 2 ≤ p) ∧ (∃ p q, S p q ∧ 2 ≤ q) ∧ ∃ p q, S p q ∧ 3 ≤ p + q

theorem one_wish_of_ins {c : Rule I} (h : ins c ≤ 1) : Downward c := fun i j hi hj => by
  have := same_of_short h (x := (i, true)) (y := (j, true)) (List.mem_filter.2 ⟨hi, rfl⟩)
    (List.mem_filter.2 ⟨hj, rfl⟩)
  exact congrArg Prod.fst this

theorem one_wish_of_outs {c : Rule I} (h : outs c ≤ 1) : Upward c := fun i j hi hj => by
  have := same_of_short h (x := (i, false)) (y := (j, false)) (List.mem_filter.2 ⟨hi, rfl⟩)
    (List.mem_filter.2 ⟨hj, rfl⟩)
  exact congrArg Prod.fst this

/-- What a kit that is not strong can make has only round trips that shrink. Here the number of plates
need not be finite. -/
theorem weak_shrinks {S : Nat → Nat → Prop} (weak : ¬ Strong S) {F : List (Rule K)} (made : Made S F)
    {read : (K → Bool) → P} {Z : Puzzle P} {d : Nat} (T : Plays (Meets F) read Z d) :
    Shrinks Z := by
  by_cases h1 : ∃ p q, S p q ∧ 2 ≤ p
  · by_cases h2 : ∃ p q, S p q ∧ 2 ≤ q
    · refine poor_shrinks (.inr (.inr fun c hc => ?_)) T
      obtain ⟨p, q, s, a, b⟩ := made c hc
      have small : ¬ 3 ≤ p + q := fun h => weak ⟨h1, h2, p, q, s, h⟩
      have := ins_outs c
      omega
    · refine poor_shrinks (.inl fun c hc => one_wish_of_outs ?_) T
      obtain ⟨p, q, s, _, b⟩ := made c hc
      have small : ¬ 2 ≤ q := fun h => h2 ⟨p, q, s, h⟩
      omega
  · refine poor_shrinks (.inr (.inl fun c hc => one_wish_of_ins ?_)) T
    obtain ⟨p, q, s, a, _⟩ := made c hc
    have small : ¬ 2 ≤ p := fun h => h1 ⟨p, q, s, h⟩
    omega

/-! ### A strong kit makes everything -/

section Relay

variable {R : Type} {σ : Fin 3 → Bool} {t : R → Fin 3 → K × Bool}

/-- The wish number `k` of the rule `r` is met. -/
def Met (t : R → Fin 3 → K × Bool) (x : K → Bool) (r : R) (k : Fin 3) : Prop :=
  x (t r k).1 = (t r k).2

/-- Every rule has a wish that is met. -/
def Good (t : R → Fin 3 → K × Bool) (x : K → Bool) : Prop := ∀ r, ∃ k, Met t x r k

/-- What the old plates show. -/
def old (s : K ⊕ (R × Fin 3) → Bool) : K → Bool := fun i => s (.inl i)

/-- The rod of the rule `r` asks for the sign `σ k` with its wish number `k`. If the rule has the same
sign there, then the rod looks at the plate itself. Otherwise it looks at a helper. The helper may be
at `σ k` only while the wish of the rule is met. -/
def Fine (σ : Fin 3 → Bool) (t : R → Fin 3 → K × Bool) (s : K ⊕ (R × Fin 3) → Bool) : Prop :=
  ∀ r, (∃ k, ((t r k).2 = σ k ∧ Met t (old s) r k) ∨ ((t r k).2 ≠ σ k ∧ s (.inr (r, k)) = σ k)) ∧
    ∀ k, (t r k).2 ≠ σ k → s (.inr (r, k)) = σ k → Met t (old s) r k

theorem fine_good {s : K ⊕ (R × Fin 3) → Bool} (h : Fine σ t s) : Good t (old s) := by
  intro r
  obtain ⟨k, hk⟩ := (h r).1
  rcases hk with ⟨_, m⟩ | ⟨ne, e⟩
  · exact ⟨k, m⟩
  · exact ⟨k, (h r).2 k ne e⟩

/-- In every rule only the wish `f r` is passed on. -/
def relay (σ : Fin 3 → Bool) (x : K → Bool) (f : R → Fin 3) : K ⊕ (R × Fin 3) → Bool
  | .inl i => x i
  | .inr (r, k) => if k = f r then σ k else !σ k

theorem relay_fine {x : K → Bool} {f : R → Fin 3} (h : ∀ r, Met t x r (f r)) :
    Fine σ t (relay σ x f) := by
  intro r
  constructor
  · refine ⟨f r, ?_⟩
    by_cases e : (t r (f r)).2 = σ (f r)
    · exact Or.inl ⟨e, h r⟩
    · exact Or.inr ⟨e, if_pos rfl⟩
  · intro k _ e
    by_cases kf : k = f r
    · rw [kf]; exact h r
    · have e' : (if k = f r then σ k else !σ k) = σ k := e
      rw [if_neg kf] at e'
      exact absurd e' (by cases σ k <;> simp)

/-- The helpers can always go over to a given wish that is met. -/
theorem relay_joined [Listed R] {s : K ⊕ (R × Fin 3) → Bool} (h : Fine σ t s)
    {f : R → Fin 3} (ok : ∀ r, Met t (old s) r (f r)) :
    Reach (fun u => Fine σ t u ∧ old u = old s) s (relay σ (old s) f) := by
  let l : List (K ⊕ (R × Fin 3)) := (Listed.all : List (R × Fin 3)).map .inr
  have inl : ∀ z : R × Fin 3, (.inr z : K ⊕ (R × Fin 3)) ∈ l := fun z =>
    List.mem_map.2 ⟨z, Listed.complete z, rfl⟩
  let s2 : K ⊕ (R × Fin 3) → Bool := fun z => match z with
    | .inl i => s (.inl i)
    | .inr (r, k) => if k = f r then σ k else s (.inr (r, k))
  have one : Reach (fun u => Fine σ t u ∧ old u = old s) s s2 := by
    obtain ⟨m, _, play⟩ := change (L := Fine σ t) (read := old) (s := s) (t := s2) l
      (fun z hz => match z, hz with
        | .inl _, hz => absurd rfl hz
        | .inr z, _ => inl z) (fun g hg => by
        have e : old g = old s := funext fun i => (hg (.inl i)).elim id id
        refine ⟨fun r => ⟨?_, fun k ne hk => ?_⟩, e⟩
        · obtain ⟨k, hk⟩ := (h r).1
          refine ⟨k, hk.imp (fun a => ⟨a.1, by rw [e]; exact a.2⟩) fun a => ⟨a.1, ?_⟩⟩
          rcases hg (.inr (r, k)) with c | c
          · rw [c]; exact a.2
          · rw [c]
            show (if k = f r then σ k else s (.inr (r, k))) = σ k
            split
            · rfl
            · exact a.2
        · rw [e]
          by_cases kf : k = f r
          · rw [kf]; exact ok r
          · refine (h r).2 k ne ?_
            rcases hg (.inr (r, k)) with c | c
            · rw [← c]; exact hk
            · rw [c] at hk
              have hk' : (if k = f r then σ k else s (.inr (r, k))) = σ k := hk
              rwa [if_neg kf] at hk')
    exact (still_play play rfl).2
  have two : Reach (fun u => Fine σ t u ∧ old u = old s2) s2 (relay σ (old s) f) := by
    obtain ⟨m, _, play⟩ := change (L := Fine σ t) (read := old) (s := s2)
      (t := relay σ (old s) f) l
      (fun z hz => match z, hz with
        | .inl _, hz => absurd rfl hz
        | .inr z, _ => inl z) (fun g hg => by
        have e : old g = old s := funext fun i => (hg (.inl i)).elim id id
        have at_f : ∀ r, g (.inr (r, f r)) = σ (f r) := fun r => by
          rcases hg (.inr (r, f r)) with c | c
          · rw [c]; exact if_pos rfl
          · rw [c]; exact if_pos rfl
        refine ⟨fun r => ⟨⟨f r, ?_⟩, fun k ne hk => ?_⟩, e⟩
        · by_cases c : (t r (f r)).2 = σ (f r)
          · exact Or.inl ⟨c, by rw [e]; exact ok r⟩
          · exact Or.inr ⟨c, at_f r⟩
        · rw [e]
          by_cases kf : k = f r
          · rw [kf]; exact ok r
          · refine (h r).2 k ne ?_
            rcases hg (.inr (r, k)) with c | c
            · rw [c] at hk
              have hk' : (if k = f r then σ k else s (.inr (r, k))) = σ k := hk
              rwa [if_neg kf] at hk'
            · rw [c] at hk
              have hk' : (if k = f r then σ k else !σ k) = σ k := hk
              rw [if_neg kf] at hk'
              exact absurd hk' (by cases σ k <;> simp))
    exact (still_play play rfl).2
  exact one.trans two

/-- If one plate moves and all rules hold before and after, then every rule has a wish that is met
before and after. -/
theorem relay_shared (sharp : ∀ r k k', (t r k).1 = (t r k').1 → (t r k).2 = (t r k').2)
    {x y : K → Bool} (hx : Good t x) (hy : Good t y) (move : OneMove x y) :
    ∃ f : R → Fin 3, ∀ r, Met t x r (f r) ∧ Met t y r (f r) := by
  refine Classical.axiomOfChoice (r := fun r k => Met t x r k ∧ Met t y r k) fun r => ?_
  obtain ⟨i, ne, rest⟩ := move
  obtain ⟨k, hk⟩ := hx r
  obtain ⟨k', hk'⟩ := hy r
  by_cases h : (t r k).1 = i
  · by_cases h' : (t r k').1 = i
    · refine absurd ?_ ne
      have a : x i = (t r k).2 := by rw [← h]; exact hk
      have b : y i = (t r k').2 := by rw [← h']; exact hk'
      rw [a, b]
      exact (sharp r k k' (h.trans h'.symm)).symm
    · exact ⟨k', (rest _ h').symm.trans hk', hk'⟩
  · exact ⟨k, hk, (rest _ h).trans hk⟩

theorem relay_move {x y : K → Bool} (f : R → Fin 3) (move : OneMove x y) :
    OneMove (relay σ x f) (relay σ y f) := by
  obtain ⟨i, ne, rest⟩ := move
  refine ⟨.inl i, ne, fun z hz => ?_⟩
  match z with
  | .inl j => exact rest j fun e => hz (by rw [e])
  | .inr _ => rfl

/-- **The signs of the wishes do not matter** as long as helpers can pass them on. -/
theorem relay_runs [Listed R] (sharp : ∀ r k k', (t r k).1 = (t r k').1 → (t r k).2 = (t r k').2)
    {read : (K → Bool) → P} {Z : Puzzle P} (T : Runs (Good t) read Z) :
    Runs (Fine σ t) (fun s => read (old s)) Z := by
  have choose : ∀ x, Good t x → ∃ f : R → Fin 3, ∀ r, Met t x r (f r) := fun x hx =>
    Classical.axiomOfChoice hx
  refine ⟨fun p => ?_, fun s s' hs hs' move => ?_, fun s s' hs hs' e => ?_, fun p q h => ?_⟩
  · obtain ⟨x, hx, e⟩ := T.shows p
    obtain ⟨f, hf⟩ := choose x hx
    exact ⟨_, relay_fine hf, e⟩
  · obtain ⟨z, ne, rest⟩ := move
    match z with
    | .inl i =>
      exact T.follows _ _ (fine_good hs) (fine_good hs')
        ⟨i, ne, fun j hj => rest (.inl j) fun e => hj (Sum.inl.inj e)⟩
    | .inr _ =>
      have e : old s' = old s := funext fun i => rest (.inl i) (by simp)
      exact Or.inl (by rw [e])
  · have walk : ∀ u, Reach (fun u => Good t u ∧ read u = read (old s)) (old s) u →
        ∀ f : R → Fin 3, (∀ r, Met t u r (f r)) →
        Reach (fun w => Fine σ t w ∧ read (old w) = read (old s)) s (relay σ u f) := by
      intro u w
      induction w with
      | stay _ =>
        intro f hf
        exact (relay_joined hs hf).mono fun w hw => ⟨hw.1, by rw [hw.2]⟩
      | @step u v w move hv ih =>
        intro f hf
        obtain ⟨g, hg⟩ := relay_shared sharp w.finish.1 hv.1 move
        have a := (ih g fun r => (hg r).1).step (relay_move g move)
          ⟨relay_fine fun r => (hg r).2, hv.2⟩
        refine a.trans ((relay_joined (s := relay σ v g) (relay_fine fun r => (hg r).2)
          (f := f) hf).mono fun w hw => ⟨hw.1, ?_⟩)
        rw [hw.2]
        exact hv.2
    obtain ⟨f, hf⟩ := choose _ (fine_good hs')
    refine (walk _ (T.inside _ _ (fine_good hs) (fine_good hs') e) f hf).trans ?_
    exact (relay_joined hs' hf).symm.mono fun w hw => ⟨hw.1, by rw [hw.2]; exact e.symm⟩
  · obtain ⟨x, y, hx, hy, ex, ey, move⟩ := T.across p q h
    obtain ⟨f, hf⟩ := relay_shared sharp hx hy move
    exact ⟨_, _, relay_fine fun r => (hf r).1, relay_fine fun r => (hf r).2, ex, ey,
      relay_move f move⟩

/-! #### The rods -/

/-- What the rod of the rule `r` asks for with its wish number `k`. -/
def slot (σ : Fin 3 → Bool) (t : R → Fin 3 → K × Bool) (r : R) (k : Fin 3) :
    (K ⊕ (R × Fin 3)) × Bool :=
  (if (t r k).2 = σ k then .inl (t r k).1 else .inr (r, k), σ k)

/-- The rod that holds a helper. -/
def holder (σ : Fin 3 → Bool) (t : R → Fin 3 → K × Bool) (r : R) (k : Fin 3) :
    List (Rule (K ⊕ (R × Fin 3))) :=
  if (t r k).2 = σ k then [] else [[(.inr (r, k), !σ k), (.inl (t r k).1, !σ k)]]

/-- All rods. -/
def relayRules [Listed R] (σ : Fin 3 → Bool) (t : R → Fin 3 → K × Bool) :
    List (Rule (K ⊕ (R × Fin 3))) :=
  (Listed.all : List R).bind fun r =>
    [slot σ t r 0, slot σ t r 1, slot σ t r 2] ::
      (holder σ t r 0 ++ (holder σ t r 1 ++ holder σ t r 2))

theorem slot_met {s : K ⊕ (R × Fin 3) → Bool} {r : R} {k : Fin 3} :
    s (slot σ t r k).1 = (slot σ t r k).2 ↔
      ((t r k).2 = σ k ∧ Met t (old s) r k) ∨ ((t r k).2 ≠ σ k ∧ s (.inr (r, k)) = σ k) := by
  unfold slot Met old
  by_cases e : (t r k).2 = σ k
  · simp [e]
  · simp [e]

theorem holder_met {s : K ⊕ (R × Fin 3) → Bool} {r : R} {k : Fin 3} :
    Meets (holder σ t r k) s ↔
      ((t r k).2 ≠ σ k → s (.inr (r, k)) = σ k → Met t (old s) r k) := by
  unfold holder Met old
  by_cases e : (t r k).2 = σ k
  · rw [if_pos e]
    exact ⟨fun _ ne => absurd e ne, fun _ => meets_nil⟩
  · rw [if_neg e]
    have e' : (t r k).2 = !σ k := by revert e; cases (t r k).2 <;> cases σ k <;> simp
    rw [meets_cons]
    constructor
    · intro ⟨⟨l, hl, el⟩, _⟩ _ h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with hl | hl
      · subst hl
        exact absurd (h.symm.trans el) (by cases σ k <;> simp)
      · subst hl
        exact el.trans e'.symm
    · intro h
      refine ⟨?_, meets_nil⟩
      by_cases c : s (.inr (r, k)) = σ k
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self _ _), (h e c).trans e'⟩
      · exact ⟨_, List.mem_cons_self _ _, by
          show s (.inr (r, k)) = !σ k
          revert c; cases s (.inr (r, k)) <;> cases σ k <;> simp⟩

theorem three_iff {p : Fin 3 → Prop} : (∃ k, p k) ↔ p 0 ∨ p 1 ∨ p 2 :=
  ⟨fun ⟨k, h⟩ => match k, h with
    | 0, h => Or.inl h
    | 1, h => Or.inr (Or.inl h)
    | 2, h => Or.inr (Or.inr h),
  fun h => h.elim (fun h => ⟨_, h⟩) fun h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩⟩

theorem every_three {p : Fin 3 → Prop} : (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, c⟩ k => match k with
    | 0 => a
    | 1 => b
    | 2 => c⟩

theorem relay_meets [Listed R] {s : K ⊕ (R × Fin 3) → Bool} :
    Meets (relayRules σ t) s ↔ Fine σ t s := by
  unfold relayRules
  rw [meets_bind]
  constructor
  · intro h r
    have a := h r (Listed.complete r)
    rw [meets_cons, meets_append, meets_append, holds_three, holder_met, holder_met, holder_met,
      slot_met, slot_met, slot_met] at a
    exact ⟨three_iff.2 a.1, every_three.2 a.2⟩
  · intro h r _
    rw [meets_cons, meets_append, meets_append, holds_three, holder_met, holder_met, holder_met,
      slot_met, slot_met, slot_met]
    exact ⟨three_iff.1 (h r).1, every_three.1 (h r).2⟩

end Relay

/-- Short rules can be written with exactly three wishes each. Rules that always hold are dropped. -/
theorem triples [Listed K] : ∀ F : List (Rule K), Short F → (∃ s, Meets F s) →
    ∃ T : List (Fin 3 → K × Bool), (∀ u, u ∈ T → ∀ k k', (u k).1 = (u k').1 → (u k).2 = (u k').2) ∧
      ∀ s, Meets F s ↔ ∀ u, u ∈ T → ∃ k, s (u k).1 = (u k).2
  | [], _, _ => ⟨[], fun _ h => absurd h (List.not_mem_nil _), fun s =>
      ⟨fun _ _ h => absurd h (List.not_mem_nil _), fun _ => meets_nil⟩⟩
  | c :: F, short, ⟨s0, h0⟩ => by
    rw [meets_cons] at h0
    obtain ⟨T, sharp, same⟩ := triples F (fun d hd => short d (List.mem_cons_of_mem _ hd))
      ⟨s0, h0.2⟩
    have three : ∃ u : Fin 3 → K × Bool, ∀ s, Holds c s ↔ ∃ k, s (u k).1 = (u k).2 := by
      have len := short c (List.mem_cons_self _ _)
      match c, len, h0.1 with
      | [], _, ⟨_, h, _⟩ => exact absurd h (List.not_mem_nil _)
      | [a], _, _ =>
        refine ⟨fun _ => a, fun s => ⟨fun ⟨l, hl, e⟩ => ⟨0, ?_⟩, fun ⟨_, e⟩ =>
          ⟨a, List.mem_cons_self _ _, e⟩⟩⟩
        rw [List.mem_singleton] at hl
        rw [← hl]
        exact e
      | [a, b], _, _ =>
        refine ⟨fun k => match k with | 0 => a | _ => b, fun s => ?_⟩
        rw [three_iff]
        constructor
        · intro ⟨l, hl, e⟩
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with h | h
          · subst h; exact Or.inl e
          · subst h; exact Or.inr (Or.inl e)
        · intro h
          rcases h with h | h | h
          · exact ⟨a, by simp, h⟩
          · exact ⟨b, by simp, h⟩
          · exact ⟨b, by simp, h⟩
      | [a, b, c], _, _ =>
        refine ⟨fun k => match k with | 0 => a | 1 => b | 2 => c, fun s => ?_⟩
        rw [three_iff]
        exact holds_three
      | _ :: _ :: _ :: _ :: _, len, _ =>
        simp only [List.length_cons] at len
        omega
    obtain ⟨u, hu⟩ := three
    by_cases good : ∀ k k', (u k).1 = (u k').1 → (u k).2 = (u k').2
    · refine ⟨u :: T, fun v hv => ?_, fun s => ?_⟩
      · rcases List.mem_cons.1 hv with e | e
        · rw [e]; exact good
        · exact sharp v e
      · rw [meets_cons, hu, same]
        constructor
        · intro ⟨a, b⟩ v hv
          rcases List.mem_cons.1 hv with e | e
          · rw [e]; exact a
          · exact b v e
        · intro h
          exact ⟨h u (List.mem_cons_self _ _), fun v hv => h v (List.mem_cons_of_mem _ hv)⟩
    · refine ⟨T, sharp, fun s => ?_⟩
      rw [meets_cons, same]
      refine ⟨fun h => h.2, fun h => ⟨(hu s).2 ?_, h⟩⟩
      -- The rule names one plate with both signs.
      obtain ⟨k, hk⟩ := Classical.not_forall.1 good
      obtain ⟨k', hk'⟩ := Classical.not_forall.1 hk
      have eq : (u k).1 = (u k').1 := Classical.byContradiction fun c => hk' fun a => absurd a c
      have ne : (u k).2 ≠ (u k').2 := fun c => hk' fun _ => c
      by_cases c : s (u k).1 = (u k).2
      · exact ⟨k, c⟩
      · refine ⟨k', ?_⟩
        rw [← eq]
        revert c ne
        cases s (u k).1 <;> cases (u k).2 <;> cases (u k').2 <;> simp

instance [Listed I] [Listed J] : Listed (I ⊕ J) where
  all := Listed.all.map .inl ++ Listed.all.map .inr
  complete a := by cases a <;> simp [Listed.complete]

/-- **A strong kit makes every puzzle.** -/
theorem strong_makes [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable)
    {S : Nat → Nat → Prop} (strong : Strong S) : Makes S Z := by
  obtain ⟨⟨p1, q1, s1, h1⟩, ⟨p2, q2, s2, h2⟩, p3, q3, s3, h3⟩ := strong
  obtain ⟨K, lk, F, read, d, short, plays⟩ := (machine_iff_undoable P start Z).1 undo
  letI := lk
  obtain ⟨s0, hs0, _⟩ := plays.shows start
  obtain ⟨T, sharp, same⟩ := triples F short ⟨s0, hs0⟩
  let t : Fin T.length → Fin 3 → K × Bool := fun r => T.get r
  have good : Meets F = Good t := by
    funext s
    refine propext ((same s).trans ⟨fun h r => h _ (List.get_mem _ _ _), fun h u hu => ?_⟩)
    obtain ⟨r, e⟩ := List.mem_iff_get.1 hu
    rw [← e]
    exact h r
  let σ : Fin 3 → Bool := fun k => decide (k.val < p3)
  have runs := runs_of_plays plays
  rw [good] at runs
  have runs' := relay_runs (σ := σ) (fun r => sharp _ (List.get_mem _ _ _)) runs
  have e : Fine σ t = Meets (relayRules σ t) := funext fun s => propext relay_meets.symm
  rw [e] at runs'
  obtain ⟨d', plays'⟩ := plays_of_runs runs'
  refine ⟨_, inferInstance, relayRules σ t, _, d', fun c hc => ?_, plays'⟩
  obtain ⟨r, _, hc⟩ := List.mem_bind.1 hc
  have pair : ∀ k, c ∈ holder σ t r k → ∃ p q, S p q ∧ ins c ≤ p ∧ outs c ≤ q := by
    intro k hc
    unfold holder at hc
    split at hc
    · exact absurd hc (List.not_mem_nil _)
    · rw [List.mem_singleton] at hc
      subst hc
      cases σ k with
      | true => exact ⟨p2, q2, s2, by simp [ins], by simpa [outs] using h2⟩
      | false => exact ⟨p1, q1, s1, by simpa [ins] using h1, by simp [outs]⟩
  rcases List.mem_cons.1 hc with h | h
  · subst h
    refine ⟨p3, q3, s3, ?_⟩
    have h0 : (slot σ t r 0).2 = decide (0 < p3) := rfl
    have h1 : (slot σ t r 1).2 = decide (1 < p3) := rfl
    have h2 : (slot σ t r 2).2 = decide (2 < p3) := rfl
    unfold ins outs
    simp only [List.filter_cons, List.filter_nil, h0, h1, h2]
    match p3, h3 with
    | 0, h3 => simp; omega
    | 1, h3 => simp; omega
    | 2, h3 => simp; omega
    | p + 3, _ => simp
  · rcases List.mem_append.1 h with h | h
    · exact pair 0 h
    · rcases List.mem_append.1 h with h | h
      · exact pair 1 h
      · exact pair 2 h

/-! ### All or nothing -/

/-- The kit without any rods. -/
def noRods : Nat → Nat → Prop := fun _ _ => False

/-- A larger kit makes at least as much. -/
theorem Makes.mono {S S' : Nat → Nat → Prop} {Z : Puzzle P} (sub : ∀ p q, S p q → S' p q)
    (h : Makes S Z) : Makes S' Z := by
  obtain ⟨K, lk, F, read, d, made, T⟩ := h
  exact ⟨K, lk, F, read, d, fun c hc =>
    let ⟨p, q, s, a, b⟩ := made c hc
    ⟨p, q, sub p q s, a, b⟩, T⟩

theorem makes_undoable {S : Nat → Nat → Prop} {Z : Puzzle P} (h : Makes S Z) : Z.Undoable :=
  let ⟨_, _, _, _, _, _, T⟩ := h
  undoable_of_plays T

/-- **A puzzle in one piece needs all three jobs or no rods at all.** Take a finite puzzle in one piece
with reversible moves and any kit of rods. The kit makes the puzzle if and only if the kit is strong or
every round trip of the puzzle shrinks. In the second case no rods are needed. -/
theorem all_or_nothing [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable) (one : OnePiece Z)
    (S : Nat → Nat → Prop) :
    (Makes S Z ↔ Strong S ∨ Shrinks Z) ∧ (Makes noRods Z ↔ Shrinks Z) := by
  have weak : ¬ Strong noRods := fun ⟨⟨_, _, h, _⟩, _⟩ => h
  have free : Shrinks Z → Makes noRods Z := fun h => by
    obtain ⟨J, lj, read, d, T⟩ := free_plates start undo h one
    exact ⟨J, lj, [], read, d, fun _ h => absurd h (List.not_mem_nil _), T⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun ⟨_, _, _, _, _, made, T⟩ => weak_shrinks weak made T, free⟩
  · by_cases strong : Strong S
    · exact Or.inl strong
    · obtain ⟨_, _, _, _, _, made, T⟩ := h
      exact Or.inr (weak_shrinks strong made T)
  · rcases h with h | h
    · exact strong_makes start undo h
    · exact (free h).mono fun _ _ h => h.elim

/-- **A puzzle with a round trip that does not shrink is made by the strong kits and by no others.** -/
theorem hole_iff [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable) (hole : ¬ Shrinks Z)
    (S : Nat → Nat → Prop) : Makes S Z ↔ Strong S := by
  refine ⟨fun h => ?_, strong_makes start undo⟩
  refine Classical.byContradiction fun weak => hole ?_
  obtain ⟨_, _, _, _, _, made, T⟩ := h
  exact weak_shrinks weak made T

/-- **The ring of five positions decides.** A kit makes every finite puzzle with reversible moves if
and only if it makes the ring of five positions, and this is the case exactly for the strong kits. -/
theorem ring_decides (S : Nat → Nat → Prop) :
    ((∀ (P : Type) (_ : Listed P) (_ : P) (Z : Puzzle P), Z.Undoable → Makes S Z) ↔
      Makes S (ring 5)) ∧ (Makes S (ring 5) ↔ Strong S) := by
  have five := hole_iff (0 : Fin 5) (ring_undoable 5) (ring_hole (Nat.le_refl 5)) S
  refine ⟨⟨fun all => all _ inferInstance 0 _ (ring_undoable 5), fun h P _ start Z undo => ?_⟩, five⟩
  exact strong_makes start undo (five.1 h)

/-- **The Rubik's Cube decides as well.** -/
theorem rubik_decides (S : Nat → Nat → Prop) : Makes S rubik ↔ Strong S := by
  obtain ⟨finite⟩ := cube_listed
  letI := finite
  exact hole_iff (after []) rubik_undoable rubik_hole S

/-! ### Single kinds of rods -/

/-- The kit with one kind of rod only. -/
def only (p q : Nat) : Nat → Nat → Prop := fun p' q' => p' = p ∧ q' = q

/-- The kit with two kinds of rods, the blocker "never both in" and the rod "one of these three is
in". -/
def blockerAndSupport : Nat → Nat → Prop := fun p q => (p = 0 ∧ q = 2) ∨ (p = 3 ∧ q = 0)

/-- **When is one kind of rod enough?** Exactly when it has at least two wishes for in and two wishes
for out. So it has to name four plates. -/
theorem one_kind_iff (p q : Nat) :
    (∀ (P : Type) (_ : Listed P) (_ : P) (Z : Puzzle P), Z.Undoable → Makes (only p q) Z) ↔
      2 ≤ p ∧ 2 ≤ q := by
  rw [(ring_decides _).1, (ring_decides _).2]
  constructor
  · intro ⟨⟨_, _, e, h⟩, ⟨_, _, e', h'⟩, _⟩
    exact ⟨e.1 ▸ h, e'.2 ▸ h'⟩
  · intro ⟨h, h'⟩
    exact ⟨⟨p, q, ⟨rfl, rfl⟩, h⟩, ⟨p, q, ⟨rfl, rfl⟩, h'⟩, p, q, ⟨rfl, rfl⟩, by omega⟩

/-- **No kind of rod with at most three wishes is enough alone**, whatever its signs are. -/
theorem no_single_kind {p q : Nat} (small : p + q ≤ 3) : ¬ Makes (only p q) (ring 5) := fun h => by
  have := (one_kind_iff p q).1 ((ring_decides _).1.2 h)
  omega

/-- **Two kinds are enough and both are needed.** Blockers for two plates and rods for three plates
make every finite puzzle with reversible moves. Blockers alone do not make the ring of five, however
many plates a blocker names. Rods "one of these is in" alone do not make it either. -/
theorem two_kinds :
    (∀ (P : Type) (_ : Listed P) (_ : P) (Z : Puzzle P), Z.Undoable → Makes blockerAndSupport Z) ∧
      (∀ q, ¬ Makes (only 0 q) (ring 5)) ∧ ∀ p, ¬ Makes (only p 0) (ring 5) := by
  refine ⟨?_, fun q h => ?_, fun p h => ?_⟩
  · rw [(ring_decides _).1, (ring_decides _).2]
    exact ⟨⟨3, 0, Or.inr ⟨rfl, rfl⟩, by decide⟩, ⟨0, 2, Or.inl ⟨rfl, rfl⟩, by decide⟩,
      3, 0, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · have := (one_kind_iff 0 q).1 ((ring_decides _).1.2 h)
    omega
  · have := (one_kind_iff p 0).1 ((ring_decides _).1.2 h)
    omega

/-! ### Puzzles in several pieces -/

section Pieces

theorem Reach.inside {G : (K → Bool) → Prop} {s t : K → Bool} (h : Reach G s t) :
    Reach (fun u => G u ∧ Reach G s u) s t := by
  induction h with
  | stay h => exact .stay ⟨h, .stay h⟩
  | step h a b ih => exact .step ih a ⟨b, .step h a b⟩

/-- All states of `L` that can be reached from `e`. -/
def Region (L : (K → Bool) → Prop) (e s : K → Bool) : Prop := L s ∧ Reach L e s

theorem region_closed {L : (K → Bool) → Prop} (closed : Closed L) (e : K → Bool) :
    Closed (Region L e) := by
  intro s t u hs ht hu
  refine ⟨closed _ _ _ hs.1 ht.1 hu.1, hs.2.trans ?_⟩
  have near : ∀ x y, OneMove x y →
      middle s y u = middle s x u ∨ OneMove (middle s x u) (middle s y u) := by
    intro x y ⟨i, _, rest⟩
    have keep : ∀ j, j ≠ i → middle s y u j = middle s x u j := fun j hj => by
      show maj _ (y j) _ = maj _ (x j) _
      rw [rest j hj]
    by_cases h : middle s y u i = middle s x u i
    · refine Or.inl (funext fun j => ?_)
      by_cases ji : j = i
      · rw [ji, h]
      · exact keep j ji
    · exact Or.inr ⟨i, h, keep⟩
  have walk := (hs.2.symm.trans ht.2).map (G' := L) (fun x => middle s x u)
    (fun x y _ _ m => near x y m) fun x hx => closed _ _ _ hs.1 hx hu.1
  have e' : middle s s u = s := middle_same s u
  simp only [e'] at walk
  exact walk

theorem region_joined {L : (K → Bool) → Prop} (e : K → Bool) :
    ∀ s t, Region L e s → Region L e t → Reach (Region L e) s t := by
  intro s t hs ht
  exact (hs.2.symm.trans ht.2).inside.mono fun u hu => ⟨hu.1, hs.2.trans hu.2⟩

/-- More free plates do no harm. -/
theorem Covers.more {J' : Type} [Listed J'] {φ : (J → Bool) → K → Bool} {L : (K → Bool) → Prop}
    (C : Covers φ L) : Covers (fun y : J ⊕ J' → Bool => φ fun j => y (.inl j)) L := by
  have pair : ∀ (z : J' → Bool) {y y' : J → Bool}, OneMove y y' →
      OneMove (join y z) (join y' z) := by
    intro z y y' ⟨i, ne, rest⟩
    refine ⟨.inl i, ne, fun w hw => ?_⟩
    match w with
    | .inl j => exact rest j fun e => hw (by rw [e])
    | .inr _ => rfl
  have split : ∀ y : J ⊕ J' → Bool,
      y = join (fun j => y (.inl j)) fun j => y (.inr j) := fun y =>
    funext fun w => by cases w <;> rfl
  refine ⟨fun y => C.legal _, fun y y' move => ?_, fun y y' e => ?_, fun x hx => ?_,
    fun x x' hx hx' move => ?_⟩
  · obtain ⟨z, ne, rest⟩ := move
    match z with
    | .inl i => exact C.near _ _ ⟨i, ne, fun j hj => rest (.inl j) fun e => hj (Sum.inl.inj e)⟩
    | .inr _ =>
      have e : (fun j => y' (.inl j)) = fun j => y (.inl j) := funext fun j => rest _ (by simp)
      exact Or.inl (by show φ _ = φ _; rw [e])
  · -- First move the additional plates and then the others.
    have one : Reach (fun z : J ⊕ J' → Bool => (φ fun j => z (.inl j)) = φ fun j => y (.inl j)) y
        (join (fun j => y (.inl j)) fun j => y' (.inr j)) := by
      obtain ⟨m, _, play⟩ := change (L := fun _ : J ⊕ J' → Bool => True)
        (read := fun z j => z (.inl j)) (s := y)
        (t := join (fun j => y (.inl j)) fun j => y' (.inr j))
        ((Listed.all : List J').map .inr) (fun w hw => match w, hw with
          | .inl _, hw => absurd rfl hw
          | .inr j, _ => List.mem_map.2 ⟨j, Listed.complete j, rfl⟩)
        fun g hg => ⟨trivial, funext fun j => (hg (.inl j)).elim id id⟩
      exact (still_play play rfl).2.mono fun z hz => by
        have h : (fun j => z (.inl j)) = fun j => y (.inl j) := hz.2
        rw [h]
    have two := (C.inside _ _ e).map
      (G' := fun z : J ⊕ J' → Bool => (φ fun j => z (.inl j)) = φ fun j => y (.inl j))
      (fun y0 : J → Bool => join y0 fun j => y' (.inr j))
      (fun _ _ _ _ m => Or.inr (pair _ m)) fun z hz => hz
    simp only [← split y'] at two
    exact one.trans two
  · obtain ⟨y, e⟩ := C.onto x hx
    exact ⟨join y fun _ => false, e⟩
  · obtain ⟨y, y', m, e, e'⟩ := C.edges x x' hx hx' move
    exact ⟨_, _, pair (fun _ => false) m, e, e'⟩

/-- The free plates may also be numbered differently. -/
theorem Covers.turn {J' : Type} {φ : (J → Bool) → K → Bool} {L : (K → Bool) → Prop}
    (C : Covers φ L) (f : J → J') (g : J' → J) (fg : ∀ j, f (g j) = j) (gf : ∀ j, g (f j) = j) :
    Covers (fun y : J' → Bool => φ fun j => y (f j)) L := by
  have back : ∀ {y y' : J → Bool}, OneMove y y' → OneMove (fun j => y (g j)) (fun j => y' (g j)) := by
    intro y y' ⟨i, ne, rest⟩
    exact ⟨f i, by show y' (g (f i)) ≠ y (g (f i)); rw [gf]; exact ne,
      fun j hj => rest _ fun e => hj (by rw [← e, fg])⟩
  have same : ∀ y : J' → Bool, (fun j => y (f (g j))) = y := fun y => funext fun j => by rw [fg]
  have same' : ∀ y : J → Bool, (fun j => y (g (f j))) = y := fun y => funext fun j => by rw [gf]
  refine ⟨fun y => C.legal _, fun y y' ⟨i, ne, rest⟩ => ?_, fun y y' e => ?_, fun x hx => ?_,
    fun x x' hx hx' move => ?_⟩
  · refine C.near _ _ ⟨g i, by show y' (f (g i)) ≠ y (f (g i)); rw [fg]; exact ne, fun j hj => ?_⟩
    exact rest _ fun e => hj (by rw [← e, gf])
  · have := (C.inside _ _ e).map
      (G' := fun z : J' → Bool => (φ fun j => z (f j)) = φ fun j => y (f j)) (fun y j => y (g j))
      (fun _ _ _ _ m => Or.inr (back m)) fun z hz => by
        show φ (fun j => z (g (f j))) = _
        rw [same']; exact hz
    simp only [same] at this
    exact this
  · obtain ⟨y, e⟩ := C.onto x hx
    exact ⟨fun j => y (g j), by show φ (fun j => y (g (f j))) = x; rw [same']; exact e⟩
  · obtain ⟨y, y', m, e, e'⟩ := C.edges x x' hx hx' move
    exact ⟨_, _, back m, by show φ (fun j => y (g (f j))) = x; rw [same']; exact e,
      by show φ (fun j => y' (g (f j))) = x'; rw [same']; exact e'⟩

/-- The two kinds of plates change their names. -/
def other {J J' : Type} : J ⊕ J' → J' ⊕ J
  | .inl j => .inr j
  | .inr j => .inl j

/-- Finitely many sets can use the same free plates. -/
theorem common_plates {M : Type} (L : M → (K → Bool) → Prop)
    (each : ∀ m, ∃ (J : Type) (_ : Listed J) (φ : (J → Bool) → K → Bool), Covers φ (L m)) :
    ∀ l : List M, ∃ (J : Type) (_ : Listed J),
      ∀ m, m ∈ l → ∃ φ : (J → Bool) → K → Bool, Covers φ (L m)
  | [] => ⟨Fin 0, inferInstance, fun m h => absurd h (List.not_mem_nil _)⟩
  | m :: l => by
    obtain ⟨J, lj, h⟩ := common_plates L each l
    obtain ⟨J', lj', φ', C'⟩ := each m
    letI := lj
    letI := lj'
    refine ⟨J ⊕ J', inferInstance, fun m' hm => ?_⟩
    rcases List.mem_cons.1 hm with e | e
    · subst e
      exact ⟨_, (C'.more (J' := J)).turn other other
        (fun j => by cases j <;> rfl) fun j => by cases j <;> rfl⟩
    · obtain ⟨φ, C⟩ := h m' e
      exact ⟨_, C.more⟩

/-- One position for every piece of the puzzle. -/
theorem chiefs {Z : Puzzle P} (undo : Z.Undoable) (start : P) : ∀ l : List P,
    ∃ (n : Nat) (c : Fin (n + 1) → P), (∀ p, p ∈ l → ∃ m, Linked Z (c m) p) ∧
      ∀ m m', Linked Z (c m) (c m') → m = m'
  | [] => ⟨0, fun _ => start, fun p h => absurd h (List.not_mem_nil _), fun m m' _ =>
      Fin.ext (by omega)⟩
  | p :: l => by
    obtain ⟨n, c, all, apart⟩ := chiefs undo start l
    by_cases h : ∃ m, Linked Z (c m) p
    · refine ⟨n, c, fun q hq => ?_, apart⟩
      rcases List.mem_cons.1 hq with e | e
      · rw [e]; exact h
      · exact all q e
    · refine ⟨n + 1, fun m => Fin.cases p c m, fun q hq => ?_, fun m m' => ?_⟩
      · rcases List.mem_cons.1 hq with e | e
        · exact ⟨0, by rw [e]; exact Linked.refl _⟩
        · obtain ⟨m, hm⟩ := all q e
          exact ⟨m.succ, hm⟩
      · refine Fin.cases ?_ (fun i => ?_) m <;> refine Fin.cases ?_ (fun j => ?_) m'
        · exact fun _ => rfl
        · exact fun hl => absurd ⟨j, Linked.symm undo hl⟩ h
        · exact fun hl => absurd ⟨i, hl⟩ h
        · exact fun hl => congrArg Fin.succ (apart i j hl)

/-! #### Plates that are locked

There are `n` pairs of plates. In every pair the two plates are both in or both out, or exactly one
of them is in. So no plate of a pair can move. Each pair looks at the one before it. This leaves
exactly `n + 1` legal states. -/

/-- The rule that asks for `a` in or for the twin at `τ`. -/
def lockRules (τ : Bool) (n : Nat) : List (Rule (Fin n × Bool)) :=
  (fins n).bind fun k =>
    [((k, false), true), ((k, true), τ)] :: [((k, false), false), ((k, true), !τ)] ::
      ((fins n).bind fun j => if k.val + 1 = j.val then [[((k, false), true), ((j, true), τ)]] else [])

/-- The legal state number `m`. The first `m` pairs are in. -/
def locked (τ : Bool) (n m : Nat) : Fin n × Bool → Bool
  | (k, false) => decide (k.val < m)
  | (k, true) => if k.val < m then !τ else τ

theorem holds_two {a b : I × Bool} {s : I → Bool} :
    Holds [a, b] s ↔ s a.1 = a.2 ∨ s b.1 = b.2 := by
  constructor
  · intro ⟨l, hl, e⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h
    · exact Or.inl (h ▸ e)
    · exact Or.inr (h ▸ e)
  · intro h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩

theorem lock_iff {τ : Bool} {n : Nat} {w : Fin n × Bool → Bool} :
    Meets (lockRules τ n) w ↔ (∀ k, w (k, true) = if w (k, false) then !τ else τ) ∧
      ∀ k j : Fin n, k.val + 1 = j.val → w (j, false) = true → w (k, false) = true := by
  have step : ∀ k j : Fin n, Meets (if k.val + 1 = j.val then
      [[((k, false), true), ((j, true), τ)]] else []) w ↔
      (k.val + 1 = j.val → w (k, false) = true ∨ w (j, true) = τ) := by
    intro k j
    by_cases h : k.val + 1 = j.val
    · rw [if_pos h, meets_cons, holds_two]
      exact ⟨fun a _ => a.1, fun a => ⟨a h, meets_nil⟩⟩
    · rw [if_neg h]
      exact ⟨fun _ a => absurd a h, fun _ => meets_nil⟩
  unfold lockRules
  rw [meets_bind]
  constructor
  · intro all
    have part : ∀ k, (w (k, false) = true ∨ w (k, true) = τ) ∧
        (w (k, false) = false ∨ w (k, true) = !τ) ∧
        ∀ j : Fin n, k.val + 1 = j.val → w (k, false) = true ∨ w (j, true) = τ := by
      intro k
      have a := all k (fins_complete _ k)
      rw [meets_cons, meets_cons, holds_two, holds_two, meets_bind] at a
      exact ⟨a.1, a.2.1, fun j => (step k j).1 (a.2.2 j (fins_complete _ j))⟩
    have twin : ∀ k, w (k, true) = if w (k, false) then !τ else τ := by
      intro k
      obtain ⟨h1, h2, _⟩ := part k
      cases h : w (k, false) with
      | true => exact h2.resolve_left (by rw [h]; simp)
      | false => exact h1.resolve_left (by rw [h]; simp)
    refine ⟨twin, fun k j kj hj => ?_⟩
    refine ((part k).2.2 j kj).resolve_right fun e => ?_
    rw [twin j, hj] at e
    exact absurd e (by cases τ <;> simp)
  · intro ⟨twin, down⟩ k _
    rw [meets_cons, meets_cons, holds_two, holds_two, meets_bind]
    refine ⟨?_, ?_, fun j _ => (step k j).2 fun kj => ?_⟩
    · show w (k, false) = true ∨ w (k, true) = τ
      rw [twin k]
      cases w (k, false) <;> simp
    · show w (k, false) = false ∨ w (k, true) = !τ
      rw [twin k]
      cases w (k, false) <;> simp
    · rw [twin j]
      cases h : w (j, false) with
      | true => exact Or.inl (down k j kj h)
      | false => exact Or.inr rfl

theorem locked_legal (τ : Bool) (n m : Nat) : Meets (lockRules τ n) (locked τ n m) := by
  refine lock_iff.2 ⟨fun k => ?_, fun k j kj h => ?_⟩
  · show (if k.val < m then !τ else τ) = if decide (k.val < m) then !τ else τ
    by_cases h : k.val < m <;> simp [h]
  · have h' : j.val < m := of_decide_eq_true h
    exact decide_eq_true (by omega)

/-- There are no other legal states. -/
theorem locked_all {τ : Bool} {n : Nat} {w : Fin n × Bool → Bool} (h : Meets (lockRules τ n) w) :
    ∃ m, m < n + 1 ∧ w = locked τ n m := by
  obtain ⟨twin, down⟩ := lock_iff.1 h
  have low : ∀ (d : Nat) (k j : Fin n), k.val + d = j.val → w (j, false) = true →
      w (k, false) = true := by
    intro d
    induction d with
    | zero =>
      intro k j e hj
      have : k = j := Fin.ext e
      rw [this]; exact hj
    | succ d ih =>
      intro k j e hj
      exact down k ⟨k.val + 1, by omega⟩ rfl (ih ⟨k.val + 1, by omega⟩ j (by simp only; omega) hj)
  have find : ∀ m, m ≤ n → (∀ k : Fin n, k.val < m → w (k, false) = true) ∨
      ∃ m', m' < n + 1 ∧ ∀ k : Fin n, w (k, false) = decide (k.val < m') := by
    intro m
    induction m with
    | zero => exact fun _ => Or.inl fun k hk => absurd hk (Nat.not_lt_zero _)
    | succ m ih =>
      intro hm
      rcases ih (by omega) with all | found
      · cases c : w (⟨m, by omega⟩, false) with
        | true =>
          refine Or.inl fun k hk => ?_
          by_cases e : k.val = m
          · have : k = ⟨m, by omega⟩ := Fin.ext e
            rw [this]; exact c
          · exact all k (by omega)
        | false =>
          refine Or.inr ⟨m, by omega, fun k => ?_⟩
          by_cases hk : k.val < m
          · rw [all k hk, decide_eq_true hk]
          · rw [decide_eq_false hk]
            cases d : w (k, false) with
            | false => rfl
            | true =>
              exact absurd (low (k.val - m) ⟨m, by omega⟩ k (by simp only; omega) d)
                (by rw [c]; simp)
      · exact Or.inr found
  have all : ∃ m', m' < n + 1 ∧ ∀ k : Fin n, w (k, false) = decide (k.val < m') := by
    rcases find n (Nat.le_refl _) with h | h
    · exact ⟨n, Nat.lt_succ_self _, fun k => by rw [h k k.isLt, decide_eq_true k.isLt]⟩
    · exact h
  obtain ⟨m, hm, e⟩ := all
  refine ⟨m, hm, funext fun z => ?_⟩
  match z with
  | (k, false) => exact e k
  | (k, true) =>
    rw [twin k, e k]
    show _ = if k.val < m then !τ else τ
    by_cases h : k.val < m <;> simp [h]

theorem locked_inj {τ : Bool} {n m m' : Nat} (hm : m < n + 1) (hm' : m' < n + 1)
    (h : locked τ n m = locked τ n m') : m = m' := by
  have key : ∀ k : Fin n, (k.val < m ↔ k.val < m') := fun k => by
    have e := congrFun h (k, false)
    have e' : decide (k.val < m) = decide (k.val < m') := e
    by_cases c : k.val < m
    · rw [decide_eq_true c] at e'
      exact ⟨fun _ => of_decide_eq_true e'.symm, fun _ => c⟩
    · rw [decide_eq_false c] at e'
      exact ⟨fun a => absurd a c, fun a => absurd (decide_eq_true a) (by rw [← e']; simp)⟩
  by_cases lt : m < m'
  · have := key ⟨m, by omega⟩
    simp only at this
    omega
  · by_cases gt : m' < m
    · have := key ⟨m', by omega⟩
      simp only at this
      omega
    · omega

/-- No plate of a pair can move. -/
theorem locked_still {τ : Bool} {n : Nat} {w w' : Fin n × Bool → Bool}
    (h : Meets (lockRules τ n) w) (h' : Meets (lockRules τ n) w') : ¬ OneMove w w' := by
  intro ⟨⟨k, b⟩, ne, rest⟩
  have a := (lock_iff.1 h).1 k
  have a' := (lock_iff.1 h').1 k
  cases b with
  | false =>
    rw [rest (k, true) (by simp), a] at a'
    revert ne a'
    cases w (k, false) <;> cases w' (k, false) <;> cases τ <;> simp
  | true =>
    rw [rest (k, false) (by simp), ← a] at a'
    exact ne a'

/-- The kit can keep regions apart. It has a rod with a wish for in and a wish for out, or a rod with
two wishes for in and a rod with two wishes for out. -/
def Parting (S : Nat → Nat → Prop) : Prop :=
  (∃ p q, S p q ∧ 1 ≤ p ∧ 1 ≤ q) ∨ ((∃ p q, S p q ∧ 2 ≤ p) ∧ ∃ p q, S p q ∧ 2 ≤ q)

theorem lock_made {S : Nat → Nat → Prop} (part : Parting S) : ∃ τ, ∀ n, Made S (lockRules τ n) := by
  have split : ∀ {τ : Bool} {n : Nat} {c : Rule (Fin n × Bool)}, c ∈ lockRules τ n →
      (∃ a b, c = [(a, true), (b, τ)]) ∨ ∃ a b, c = [(a, false), (b, !τ)] := by
    intro τ n c hc
    obtain ⟨k, _, hc⟩ := List.mem_bind.1 hc
    rcases List.mem_cons.1 hc with h | h
    · exact Or.inl ⟨_, _, h⟩
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inr ⟨_, _, h⟩
      · obtain ⟨j, _, h⟩ := List.mem_bind.1 h
        split at h
        · exact Or.inl ⟨_, _, List.mem_singleton.1 h⟩
        · exact absurd h (List.not_mem_nil _)
  rcases part with ⟨p, q, s, hp, hq⟩ | ⟨⟨p, q, s, hp⟩, p', q', s', hq⟩
  · refine ⟨false, fun n c hc => ⟨p, q, s, ?_⟩⟩
    rcases split hc with ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> subst e <;> simp [ins, outs] <;> omega
  · refine ⟨true, fun n c hc => ?_⟩
    rcases split hc with ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> subst e
    · exact ⟨p, q, s, by simpa [ins] using hp, by simp [outs]⟩
    · exact ⟨p', q', s', by simp [ins], by simpa [outs] using hq⟩

/-- **Plates in separate regions.** If every round trip shrinks, then a kit that can keep regions apart
makes the puzzle, also when it has several pieces. -/
theorem parting_makes [Listed P] (start : P) {Z : Puzzle P} (undo : Z.Undoable)
    (shrinks : Shrinks Z) {S : Nat → Nat → Prop} (part : Parting S) : Makes S Z := by
  obtain ⟨K, lk, F, read, d, two, plays⟩ := (two_piece_iff P start Z).2 ⟨undo, shrinks⟩
  letI := lk
  have closed := closed_of_width two
  have T := runs_of_plays plays
  obtain ⟨n, c, chief, apart⟩ := chiefs undo start Listed.all
  -- One region of the first machine for every piece of the puzzle.
  obtain ⟨e, he⟩ := Classical.axiomOfChoice (r := fun m s => Meets F s ∧ read s = c m)
    fun m => T.shows (c m)
  have reach : ∀ {m s}, Meets F s → (Region (Meets F) (e m) s ↔ Linked Z (c m) (read s)) := by
    intro m s hs
    constructor
    · intro ⟨_, walk⟩
      have : ∀ u, Reach (Meets F) (e m) u → Linked Z (c m) (read u) := by
        intro u w
        induction w with
        | stay _ => rw [(he m).2]; exact Linked.refl _
        | step w a b ih =>
          rcases T.follows _ _ w.finish b a with h | h
          · rw [← h]; exact ih
          · exact ih.trans ⟨_, .move .stay h⟩
      exact this s walk
    · intro ⟨r, path⟩
      obtain ⟨k, len, route⟩ := route_of_path path
      rw [← (he m).2] at route
      obtain ⟨_, play⟩ := (plays.same k _ s (he m).1 hs).2 route
      refine ⟨hs, ?_⟩
      clear len route path hs
      induction play with
      | stay h => exact .stay h
      | still _ a b _ ih => exact .step ih a b
      | turn _ a b _ ih => exact .step ih a b
  obtain ⟨J, lj, cover⟩ := common_plates (fun m => Region (Meets F) (e m)) (fun m =>
    covered _ Listed.all (Nat.le_refl _) (region_closed closed _)
      (straight_of_joined (region_closed closed _) (region_joined _)) (e m)
      ⟨(he m).1, .stay (he m).1⟩ fun s _ i hi => absurd (Listed.complete i) hi) (fins (n + 1))
  letI := lj
  obtain ⟨φ, C⟩ := Classical.axiomOfChoice (r := fun m (φ : (J → Bool) → K → Bool) =>
    Covers φ (Region (Meets F) (e m))) fun m => cover m (fins_complete _ m)
  obtain ⟨τ, made⟩ := lock_made part
  -- The locked plates say which region is shown.
  obtain ⟨which, hw⟩ := Classical.axiomOfChoice
    (r := fun (w : Fin n × Bool → Bool) (m : Fin (n + 1)) =>
      Meets (lockRules τ n) w → w = locked τ n m.val) fun w => by
    by_cases h : Meets (lockRules τ n) w
    · obtain ⟨m, hm, e⟩ := locked_all h
      exact ⟨⟨m, hm⟩, fun _ => e⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  have which_locked : ∀ m : Fin (n + 1), which (locked τ n m.val) = m := fun m =>
    Fin.ext (locked_inj (which _).isLt m.isLt (hw _ (locked_legal τ n m.val)).symm)
  let G : List (Rule ((Fin n × Bool) ⊕ J)) :=
    (lockRules τ n).map fun r => r.map fun l => (.inl l.1, l.2)
  have lock : ∀ s, Meets G s ↔ Meets (lockRules τ n) fun z => s (.inl z) := by
    intro s
    constructor
    · intro h r hr
      obtain ⟨l, hl, e⟩ := h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
      obtain ⟨l', hl', e'⟩ := List.mem_map.1 hl
      subst e'
      exact ⟨l', hl', e⟩
    · intro h r hr
      obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
      subst e
      obtain ⟨l, hl, e⟩ := h r' hr'
      exact ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, e⟩
  let show' : ((Fin n × Bool) ⊕ J → Bool) → P := fun s =>
    read (φ (which fun z => s (.inl z)) fun j => s (.inr j))
  have legal : ∀ (m : Fin (n + 1)) (y : J → Bool), Meets G (join (locked τ n m.val) y) :=
    fun m y => (lock _).2 (locked_legal τ n m.val)
  have shown : ∀ (m : Fin (n + 1)) (y : J → Bool),
      show' (join (locked τ n m.val) y) = read (φ m y) := fun m y => by
    show read (φ (which (locked τ n m.val)) y) = _
    rw [which_locked]
  have step : ∀ (m : Fin (n + 1)) {y y' : J → Bool}, OneMove y y' →
      OneMove (join (locked τ n m.val) y) (join (locked τ n m.val) y') := by
    intro m y y' ⟨i, ne, rest⟩
    refine ⟨.inr i, ne, fun w hw => ?_⟩
    match w with
    | .inl _ => rfl
    | .inr j => exact rest j fun e => hw (by rw [e])
  have form : ∀ s, Meets G s → ∃ (m : Fin (n + 1)) (y : J → Bool), s = join (locked τ n m.val) y := by
    intro s hs
    refine ⟨which fun z => s (.inl z), fun j => s (.inr j), funext fun z => ?_⟩
    match z with
    | .inl z => exact congrFun (hw _ ((lock s).1 hs)) z
    | .inr _ => rfl
  have runs : Runs (Meets G) show' Z := by
    refine ⟨fun p => ?_, fun s s' hs hs' move => ?_, fun s s' hs hs' same => ?_, fun p q h => ?_⟩
    · obtain ⟨m, hm⟩ := chief p (Listed.complete p)
      obtain ⟨s, hs, es⟩ := T.shows p
      obtain ⟨y, ey⟩ := (C m).onto s ((reach hs).2 (by rw [es]; exact hm))
      exact ⟨_, legal m y, by rw [shown, ey, es]⟩
    · obtain ⟨m, y, e1⟩ := form s hs
      obtain ⟨z, ne, rest⟩ := move
      match z with
      | .inl z =>
        exact absurd ⟨z, ne, fun w hw => rest (.inl w) fun e => hw (Sum.inl.inj e)⟩
          (locked_still ((lock s).1 hs) ((lock s').1 hs'))
      | .inr j =>
        have e2 : s' = join (locked τ n m.val) fun j => s' (.inr j) := funext fun w => by
          match w with
          | .inl w => rw [rest (.inl w) (by simp), e1]; rfl
          | .inr _ => rfl
        have mv : OneMove y fun j => s' (.inr j) := by
          refine ⟨j, ?_, fun k hk => ?_⟩
          · rw [e1] at ne; exact ne
          · have := rest (.inr k) fun e => hk (Sum.inr.inj e)
            rw [e1] at this
            exact this
        rw [e1, e2, shown, shown]
        rcases (C m).near _ _ mv with h | h
        · exact Or.inl (by rw [h])
        · exact T.follows _ _ ((C m).legal _).1 ((C m).legal _).1 h
    · obtain ⟨m, y, e1⟩ := form s hs
      obtain ⟨m', y', e2⟩ := form s' hs'
      subst e1; subst e2
      rw [shown, shown] at same
      have a := (C m).legal y
      have b := (C m').legal y'
      have l1 := (reach a.1).1 a
      have l2 := (reach b.1).1 b
      rw [← same] at l2
      have mm : m = m' := apart m m' (l1.trans (Linked.symm undo l2))
      subst mm
      have walk := (T.inside _ _ a.1 b.1 same).inside.mono
        (G' := fun u => Region (Meets F) (e m) u ∧ read u = read (φ m y)) fun u hu =>
          ⟨⟨hu.1.1, a.2.trans (hu.2.mono fun _ h => h.1)⟩, hu.1.2⟩
      have up := (C m).follow (fun _ h => h.1) walk y y' rfl rfl
      exact up.map (G' := fun u => Meets G u ∧ show' u = show' (join (locked τ n m.val) y))
        (fun y => join (locked τ n m.val) y) (fun _ _ _ _ mv => Or.inr (step m mv)) fun z hz =>
          ⟨legal m z, by rw [shown, shown]; exact hz.2⟩
    · obtain ⟨m, hm⟩ := chief p (Listed.complete p)
      obtain ⟨u, v, hu, hv, eu, ev, mv⟩ := T.across p q h
      have ru := (reach (m := m) hu).2 (by rw [eu]; exact hm)
      have rv := (reach (m := m) hv).2 (by rw [ev]; exact hm.trans ⟨_, .move .stay h⟩)
      obtain ⟨y, y', yy, ey, ey'⟩ := (C m).edges u v ru rv mv
      exact ⟨_, _, legal m y, legal m y', by rw [shown, ey, eu], by rw [shown, ey', ev], step m yy⟩
  obtain ⟨d', plays'⟩ := plays_of_runs runs
  refine ⟨_, inferInstance, G, show', d', fun r hr => ?_, plays'⟩
  obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
  subst e
  obtain ⟨p, q, s, a, b⟩ := made n r' hr'
  have counts : ∀ r : Rule (Fin n × Bool),
      ins (r.map fun l => ((.inl l.1 : (Fin n × Bool) ⊕ J), l.2)) = ins r ∧
      outs (r.map fun l => ((.inl l.1 : (Fin n × Bool) ⊕ J), l.2)) = outs r := by
    intro r
    induction r with
    | nil => exact ⟨rfl, rfl⟩
    | cons l r ih =>
      obtain ⟨i, b⟩ := l
      unfold ins outs at ih ⊢
      cases b <;> simp only [List.map_cons, List.filter_cons, Bool.not_true, Bool.not_false,
        if_true, Bool.false_eq_true, if_false, List.length_cons, ih.1, ih.2, and_self]
  exact ⟨p, q, s, by rw [(counts r').1]; exact a, by rw [(counts r').2]; exact b⟩

/-- A kit that cannot keep regions apart makes only puzzles in one piece, unless it is strong. -/
theorem one_piece_of_makes {S : Nat → Nat → Prop} (none : ¬ Parting S) {Z : Puzzle P}
    (h : Makes S Z) : OnePiece Z := by
  obtain ⟨K, lk, F, read, d, made, T⟩ := h
  letI := lk
  -- Every rule asks for one plate at a fixed place, or all its wishes have the sign `b`.
  have pure : ∃ b : Bool, ∀ c, c ∈ F → (∀ l, l ∈ c → l.2 = b) ∨ ∃ i, ∀ l, l ∈ c → l = (i, !b) := by
    have mixed : ∀ c, c ∈ F → ins c = 0 ∨ outs c = 0 := fun c hc => by
      obtain ⟨p, q, s, a, b⟩ := made c hc
      refine Classical.byContradiction fun h => none (Or.inl ⟨p, q, s, ?_, ?_⟩) <;> omega
    have signs : ∀ (c : Rule K) (b : Bool), (c.filter fun l => l.2 == !b).length = 0 →
        ∀ l, l ∈ c → l.2 = b := fun c b h l hl => by
      refine Classical.byContradiction fun ne => ?_
      have : l ∈ c.filter fun l => l.2 == !b := List.mem_filter.2 ⟨hl, by
        revert ne; cases l.2 <;> cases b <;> simp⟩
      rw [List.length_eq_zero.1 h] at this
      exact absurd this (List.not_mem_nil _)
    have noIns : ∀ c : Rule K, ins c = 0 → ∀ l, l ∈ c → l.2 = false := fun c h =>
      signs c false (by rw [← h]; unfold ins; congr 2; funext l; cases l.2 <;> rfl)
    have noOuts : ∀ c : Rule K, outs c = 0 → ∀ l, l ∈ c → l.2 = true := fun c h =>
      signs c true (by rw [← h]; unfold outs; congr 2; funext l; cases l.2 <;> rfl)
    by_cases big : ∃ p q, S p q ∧ 2 ≤ p
    · refine ⟨true, fun c hc => ?_⟩
      rcases mixed c hc with h | h
      · obtain ⟨p, q, s, _, b⟩ := made c hc
        have small : outs c ≤ 1 := Classical.byContradiction fun n =>
          none (Or.inr ⟨big, p, q, s, by omega⟩)
        by_cases e : c = []
        · exact Or.inl fun l hl => absurd (e ▸ hl) (List.not_mem_nil _)
        · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c e
          have len : c.length ≤ 1 := by rw [← ins_outs, h]; omega
          refine Or.inr ⟨l.1, fun l' hl' => ?_⟩
          rw [same_of_short len hl' hl]
          exact Prod.ext rfl (noIns c h l hl)
      · exact Or.inl (noOuts c h)
    · refine ⟨false, fun c hc => ?_⟩
      rcases mixed c hc with h | h
      · exact Or.inl (noIns c h)
      · obtain ⟨p, q, s, a, _⟩ := made c hc
        have small : ins c ≤ 1 := Classical.byContradiction fun n => big ⟨p, q, s, by omega⟩
        by_cases e : c = []
        · exact Or.inl fun l hl => absurd (e ▸ hl) (List.not_mem_nil _)
        · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c e
          have len : c.length ≤ 1 := by rw [← ins_outs, h]; omega
          refine Or.inr ⟨l.1, fun l' hl' => ?_⟩
          rw [same_of_short len hl' hl]
          exact Prod.ext rfl (noOuts c h l hl)
  obtain ⟨b, pure⟩ := pure
  -- Two states are joined through the state in which a plate is at `b` if it is so in one of them.
  have join' : ∀ s u, Meets F s → Meets F u → (∀ i, s i = b → u i = b) → Reach (Meets F) s u := by
    intro s u hs hu le
    obtain ⟨m, _, play⟩ := change (L := Meets F) (read := fun _ => ()) (s := s) (t := u)
      Listed.all (fun i _ => Listed.complete i) fun f hf => ⟨fun c hc => by
        rcases pure c hc with all | ⟨i, all⟩
        · obtain ⟨l, hl, e⟩ := hs c hc
          refine ⟨l, hl, ?_⟩
          rcases hf l.1 with h | h
          · rw [h, e]
          · rw [h, all l hl]; exact le _ (by rw [e, all l hl])
        · obtain ⟨l, hl, e⟩ := hs c hc
          obtain ⟨l', hl', e'⟩ := hu c hc
          refine ⟨l, hl, ?_⟩
          rcases hf l.1 with h | h
          · rw [h, e]
          · rw [h, all l hl]; rw [all l' hl'] at e'; exact e', rfl⟩
    exact (still_play play rfl).2.mono fun _ h => h.1
  have joined : ∀ s t, Meets F s → Meets F t → Reach (Meets F) s t := by
    intro s t hs ht
    let u : K → Bool := fun i => if s i = b then b else t i
    have hu : Meets F u := fun c hc => by
      rcases pure c hc with all | ⟨i, all⟩
      · obtain ⟨l, hl, e⟩ := hs c hc
        refine ⟨l, hl, ?_⟩
        show (if s l.1 = b then b else t l.1) = l.2
        rw [if_pos (by rw [e, all l hl]), all l hl]
      · obtain ⟨l, hl, e⟩ := hs c hc
        obtain ⟨l', hl', e'⟩ := ht c hc
        refine ⟨l, hl, ?_⟩
        rw [all l hl] at e ⊢
        rw [all l' hl'] at e'
        show (if s i = b then b else t i) = !b
        rw [if_neg (by rw [e]; cases b <;> simp)]
        exact e'
    refine (join' s u hs hu fun i h => if_pos h).trans (join' t u ht hu fun i h => ?_).symm
    show (if s i = b then b else t i) = b
    rw [h]; exact ite_self _
  intro p q
  obtain ⟨s, hs, es⟩ := T.shows p
  obtain ⟨t, ht, et⟩ := T.shows q
  have walk := joined s t hs ht
  have : ∀ u, Reach (Meets F) s u → ∃ k, Z.Route (read s) k (read u) := by
    intro u w
    induction w with
    | stay _ => exact ⟨0, .stay⟩
    | step w a b ih =>
      obtain ⟨k, route⟩ := ih
      rcases follows_of_plays T _ _ w.finish b a with h | h
      · exact ⟨k, by rw [← h]; exact route⟩
      · exact ⟨k + 1, .move route h⟩
  rw [← es, ← et]
  exact this t walk

/-- **What a kit of rods can make.** Take a finite puzzle with reversible moves and a kit of rods. The
kit makes the puzzle if and only if the kit is strong, or every round trip of the puzzle shrinks and
the puzzle is in one piece or the kit can keep regions apart. So every kit has one of three powers. -/
theorem kit_iff [Listed P] (start : P) (Z : Puzzle P) (S : Nat → Nat → Prop) :
    Makes S Z ↔ Z.Undoable ∧ (Strong S ∨ (Shrinks Z ∧ (OnePiece Z ∨ Parting S))) := by
  constructor
  · intro h
    refine ⟨makes_undoable h, ?_⟩
    by_cases strong : Strong S
    · exact Or.inl strong
    · refine Or.inr ⟨?_, ?_⟩
      · obtain ⟨_, _, _, _, _, made, T⟩ := h
        exact weak_shrinks strong made T
      · by_cases part : Parting S
        · exact Or.inr part
        · exact Or.inl (one_piece_of_makes part h)
  · intro ⟨undo, h⟩
    rcases h with h | ⟨h, h' | h'⟩
    · exact strong_makes start undo h
    · exact ((all_or_nothing start undo h' S).1).2 (Or.inr h)
    · exact parting_makes start undo h h'

end Pieces

end RodKinds

#print axioms RodKinds.two_kinds
#print axioms RodKinds.one_kind_iff
#print axioms RodKinds.ring_decides
#print axioms RodKinds.rubik_decides
#print axioms RodKinds.kit_iff
