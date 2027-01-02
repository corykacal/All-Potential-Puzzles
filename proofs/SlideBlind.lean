/-!
Every sliding puzzle can be solved with closed eyes.

Take a puzzle whose pieces only slide, like blocks in a tray, sticks that are pulled out of each
other along straight lines, or a ball that goes step by step through a maze. Write down one list of
pushes. Somebody mixes the puzzle and puts it into a dark box. Now make the pushes of the list, one
after the other, without looking. A push that is blocked does nothing. At the end the puzzle is
solved, no matter how it was mixed. This file proves that there is such a list for every sliding
puzzle.

This file stands alone. Its companion `BlindPlay.lean` is about machines of two-position pieces.

What is proved:

* `one_program`. A position is described by whole numbers, one for every piece and every direction.
  The puzzle has N positions, every number stays in a range of length B, and the goal can be
  reached from every position with at most D pushes. Then there is one list of at most
  N (B D (D + 1) / 2 + D) pushes that ends at the goal from every position.
* `sliding_puzzle`. Finitely many pieces slide in a finite box, in any number of directions. Any
  positions may be legal. A push may shift one piece, or several pieces together, by a fixed
  amount, and every push can be taken back. Then there is for every goal one list that ends at the
  goal from every legal position from which the goal can be reached.
* `turns_keep_apart`. A puzzle that is moved by turns, like the Rubik's Cube, is different. A turn
  is never blocked and never brings two different positions together. So no list of turns solves
  two different positions.

How the proof works. Take two copies of the puzzle in different positions and make the same pushes
on both. Push along the way that leads from the first copy to the second. As long as no push is
blocked for the second copy, both copies are shifted by the same amounts. After the whole way the
first copy is where the second copy was, and the same way leads from it to the second copy again. In
a box this cannot go on forever (`drift`). So some push is blocked for the second copy but not for
the first, and then the way between them is one push shorter. After a while the copies are in the
same position (`meet`), and from then on they stay together. Do this for all positions, one after
the other (`gather`).

This is the way in which particles in a flat maze are collected by a shared force in A. V. Mahadev,
D. Krupke, J.-M. Reinhardt, S. P. Fekete and A. T. Becker, Collecting a Swarm in a Grid Environment
Using Shared, Global Inputs, https://arxiv.org/abs/1701.00441, Theorems 1 and 3. There the maze is
a finite part of the square grid. Here the positions of a puzzle take the place of the cells.

What is not covered. Every push has to shift the position by an amount that depends only on the
push. So pieces that slide until they hit something are not covered, and wheels that can go around
without end are not covered. The list is not the shortest one, and it is not said how hard it is to
find. Solid parts and friction are not covered.
-/

namespace SlideBlind

variable {I M : Type}

/-! ### Sliding puzzles -/

/-- A puzzle whose pieces slide. A position is described by whole numbers. There is one number for
every piece and every direction of space, and `I` is the collection of their names. `M` is the
collection of the possible pushes. -/
structure Sliding (I M : Type) where
  /-- The amount by which a push shifts every number. -/
  shift : M → I → Int
  /-- The way is free for the push at this position. -/
  free : M → (I → Int) → Prop

open Classical in
/-- A push shifts the position by its fixed amount if the way is free. Otherwise it is blocked and
nothing happens. -/
noncomputable def Sliding.push (Z : Sliding I M) (m : M) (s : I → Int) : I → Int :=
  if Z.free m s then fun i => s i + Z.shift m i else s

/-- The position after all pushes of a list. -/
noncomputable def Sliding.run (Z : Sliding I M) : List M → (I → Int) → I → Int
  | [], s => s
  | m :: w, s => Z.run w (Z.push m s)

/-- Every push of the list changes the position when the list runs from `s`. -/
def Sliding.Active (Z : Sliding I M) : List M → (I → Int) → Prop
  | [], _ => True
  | m :: w, s => Z.push m s ≠ s ∧ Z.Active w (Z.push m s)

/-- The sum of all shifts of a list. -/
def Sliding.total (Z : Sliding I M) : List M → I → Int
  | [], _ => 0
  | m :: w, i => Z.shift m i + Z.total w i

section Basics

variable {Z : Sliding I M}

theorem run_append : ∀ (u v : List M) (s : I → Int), Z.run (u ++ v) s = Z.run v (Z.run u s)
  | [], _, _ => rfl
  | m :: u, v, s => run_append u v (Z.push m s)

theorem push_shift {m : M} {s : I → Int} (h : Z.push m s ≠ s) (i : I) :
    Z.push m s i = s i + Z.shift m i := by
  unfold Sliding.push at h ⊢
  split at h
  · rename_i f; rw [if_pos f]
  · exact absurd rfl h

/-- If no push is blocked, then the list shifts the position by the sum of its shifts. -/
theorem run_total : ∀ (w : List M) {s : I → Int}, Z.Active w s → ∀ i,
    Z.run w s i = s i + Z.total w i
  | [], s, _, i => by show s i = s i + 0; omega
  | m :: w, s, a, i => by
    show Z.run w (Z.push m s) i = s i + (Z.shift m i + Z.total w i)
    rw [run_total w a.2 i, push_shift a.1 i]
    omega

theorem active_append : ∀ (u v : List M) (s : I → Int),
    Z.Active (u ++ v) s ↔ Z.Active u s ∧ Z.Active v (Z.run u s)
  | [], _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | m :: u, v, s => by
    have ih := active_append u v (Z.push m s)
    exact ⟨fun h => ⟨⟨h.1, (ih.1 h.2).1⟩, (ih.1 h.2).2⟩, fun h => ⟨h.1.1, ih.2 ⟨h.1.2, h.2⟩⟩⟩

theorem first_idle : ∀ (w : List M) {t : I → Int}, ¬ Z.Active w t →
    ∃ u m v, w = u ++ m :: v ∧ Z.Active u t ∧ Z.push m (Z.run u t) = Z.run u t
  | [], _, h => absurd trivial h
  | m :: w, t, h => by
    by_cases e : Z.push m t = t
    · exact ⟨[], m, w, rfl, trivial, e⟩
    · obtain ⟨u, n, v, hw, a, i⟩ := first_idle w fun a => h ⟨e, a⟩
      exact ⟨m :: u, n, v, by rw [hw]; rfl, ⟨e, a⟩, i⟩

/-- Pushes that do nothing can be left out. -/
theorem make_active : ∀ (w : List M) (s : I → Int),
    ∃ w' : List M, w'.length ≤ w.length ∧ Z.Active w' s ∧ Z.run w' s = Z.run w s
  | [], _ => ⟨[], Nat.le_refl _, trivial, rfl⟩
  | m :: w, s => by
    obtain ⟨w', h1, h2, h3⟩ := make_active w (Z.push m s)
    by_cases e : Z.push m s = s
    · refine ⟨w', Nat.le_succ_of_le h1, by rw [e] at h2; exact h2, ?_⟩
      show _ = Z.run w (Z.push m s)
      rw [← h3, e]
    · exact ⟨m :: w', Nat.succ_le_succ h1, ⟨e, h2⟩, h3⟩

theorem run_stays {X : (I → Int) → Prop} (closed : ∀ m s, X s → X (Z.push m s)) :
    ∀ (w : List M) {s : I → Int}, X s → X (Z.run w s)
  | [], _, h => h
  | m :: w, _, h => run_stays closed w (closed m _ h)

end Basics

/-! ### Two positions can be brought together -/

section Meet

variable {Z : Sliding I M} {X : (I → Int) → Prop} {B : Nat}

/-- A list of pushes that is not blocked and does not come back shifts some number in one
direction. In a box this cannot go on forever. -/
theorem drift (range : ∀ i, ∃ lo : Int, ∀ s, X s → lo ≤ s i ∧ s i ≤ lo + B)
    (closed : ∀ m s, X s → X (Z.push m s)) {w : List M} {i : I} (h : Z.total w i ≠ 0) :
    ∃ f : (I → Int) → Nat, (∀ s, X s → f s ≤ B) ∧
      ∀ s, X s → Z.Active w s → f (Z.run w s) < f s := by
  obtain ⟨lo, hlo⟩ := range i
  by_cases up : 0 < Z.total w i
  · refine ⟨fun s => (lo + B - s i).toNat, fun s hs => ?_, fun s hs a => ?_⟩
    · have h := hlo s hs
      have e := Int.toNat_of_nonneg (show 0 ≤ lo + B - s i by omega)
      show (lo + B - s i).toNat ≤ B
      omega
    · have h1 := hlo s hs
      have h2 := hlo _ (run_stays closed w hs)
      show (lo + B - Z.run w s i).toNat < (lo + B - s i).toNat
      rw [run_total w a i] at h2 ⊢
      have e1 := Int.toNat_of_nonneg (show 0 ≤ lo + B - s i by omega)
      have e2 := Int.toNat_of_nonneg (show 0 ≤ lo + B - (s i + Z.total w i) by omega)
      omega
  · refine ⟨fun s => (s i - lo).toNat, fun s hs => ?_, fun s hs a => ?_⟩
    · have h := hlo s hs
      have e := Int.toNat_of_nonneg (show 0 ≤ s i - lo by omega)
      show (s i - lo).toNat ≤ B
      omega
    · have h1 := hlo s hs
      have h2 := hlo _ (run_stays closed w hs)
      show (Z.run w s i - lo).toNat < (s i - lo).toNat
      rw [run_total w a i] at h2 ⊢
      have e1 := Int.toNat_of_nonneg (show 0 ≤ s i - lo by omega)
      have e2 := Int.toNat_of_nonneg (show 0 ≤ s i + Z.total w i - lo by omega)
      omega

/-- **Two positions can be brought together without looking.** All numbers lie in a range of
length `B`, and `n` pushes lead from the first position to the second. Then there is a list of at
most `B n (n + 1) / 2` pushes that leads both to the same position. -/
theorem meet (range : ∀ i, ∃ lo : Int, ∀ s, X s → lo ≤ s i ∧ s i ≤ lo + B)
    (closed : ∀ m s, X s → X (Z.push m s)) : ∀ (n : Nat) (w : List M) {s : I → Int},
    w.length ≤ n → X s → Z.Active w s →
    ∃ prog : List M, 2 * prog.length ≤ B * (n * (n + 1)) ∧
      Z.run prog s = Z.run prog (Z.run w s)
  | 0, w, s, hn, _, _ => by
    have e : w = [] := List.length_eq_zero.1 (Nat.le_zero.1 hn)
    rw [e]
    exact ⟨[], Nat.zero_le _, rfl⟩
  | n + 1, w, s, hn, hs, a => by
    by_cases zero : ∀ i, Z.total w i = 0
    · refine ⟨[], Nat.zero_le _, ?_⟩
      show s = Z.run w s
      funext i
      rw [run_total w a i, zero i]
      omega
    · obtain ⟨i, hi⟩ := Classical.not_forall.1 zero
      obtain ⟨f, fB, fall⟩ := drift range closed hi
      -- If a push is idle for the second position, the distance shrinks.
      have shrink : ∀ {s : I → Int}, X s → Z.Active w s → ¬ Z.Active w (Z.run w s) →
          ∃ prog : List M, 2 * prog.length ≤ 2 * (n + 1) + B * (n * (n + 1)) ∧
            Z.run prog s = Z.run prog (Z.run w s) := by
        intro s hs a b
        obtain ⟨u, m, v, hw, au, idle⟩ := first_idle w b
        have len : u.length + v.length + 1 = w.length := by
          rw [hw, List.length_append, List.length_cons]; omega
        have a' := a
        rw [hw] at a'
        obtain ⟨_, _, av⟩ := (active_append u (m :: v) s).1 a'
        have back : Z.run v (Z.push m (Z.run u s)) = Z.run w s := by
          rw [hw, run_append]; rfl
        have next : Z.Active (v ++ u) (Z.push m (Z.run u s)) :=
          (active_append v u _).2 ⟨av, by rw [back]; exact au⟩
        obtain ⟨prog, hp, e⟩ := meet range closed n (v ++ u)
          (by rw [List.length_append]; omega) (closed m _ (run_stays closed u hs)) next
        refine ⟨(u ++ [m]) ++ prog, ?_, ?_⟩
        · rw [List.length_append, List.length_append, List.length_singleton]
          omega
        · have p1 : Z.run (u ++ [m]) s = Z.push m (Z.run u s) := by rw [run_append]; rfl
          have p2 : Z.run (u ++ [m]) (Z.run w s) = Z.run u (Z.run w s) := by
            rw [run_append]; exact idle
          rw [run_append (u ++ [m]), run_append (u ++ [m]), p1, p2, e, run_append, back]
      -- Otherwise both positions walk on along the same way, but only a few times.
      have walk : ∀ (r : Nat) {s : I → Int}, X s → Z.Active w s → f (Z.run w s) ≤ r →
          ∃ prog : List M, 2 * prog.length ≤ 2 * ((r + 1) * (n + 1)) + B * (n * (n + 1)) ∧
            Z.run prog s = Z.run prog (Z.run w s) := by
        intro r
        induction r with
        | zero =>
          intro s hs a hr
          have b : ¬ Z.Active w (Z.run w s) := fun b => by
            have := fall _ (run_stays closed w hs) b
            omega
          obtain ⟨prog, hp, e⟩ := shrink hs a b
          exact ⟨prog, by omega, e⟩
        | succ r ih =>
          intro s hs a hr
          by_cases b : Z.Active w (Z.run w s)
          · have h := fall _ (run_stays closed w hs) b
            obtain ⟨prog, hp, e⟩ := ih (run_stays closed w hs) b (by omega)
            refine ⟨w ++ prog, ?_, by rw [run_append, run_append]; exact e⟩
            rw [List.length_append, Nat.succ_mul (r + 1)]
            omega
          · obtain ⟨prog, hp, e⟩ := shrink hs a b
            refine ⟨prog, Nat.le_trans hp (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) _), e⟩
            exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have h1 := fall s hs a
      have h2 := fB s hs
      obtain ⟨prog, hp, e⟩ := walk (B - 1) hs a (by omega)
      refine ⟨prog, Nat.le_trans hp (Nat.le_of_eq ?_), e⟩
      rw [show B - 1 + 1 = B by omega, ← Nat.mul_assoc 2, Nat.mul_comm 2 B, Nat.mul_assoc B 2,
        ← Nat.mul_add, ← Nat.add_mul, Nat.add_comm 2 n, Nat.mul_comm (n + 2)]

/-- One list for all positions of a list `ss`. Add the positions one after the other. -/
theorem gather {D : Nat} (range : ∀ i, ∃ lo : Int, ∀ s, X s → lo ≤ s i ∧ s i ≤ lo + B)
    (closed : ∀ m s, X s → X (Z.push m s)) {goal : I → Int}
    (near : ∀ s, X s → ∃ w : List M, w.length ≤ D ∧ Z.run w s = goal) : ∀ ss : List (I → Int),
    (∀ s, s ∈ ss → X s) → ∃ prog : List M,
      2 * prog.length ≤ ss.length * (B * (D * (D + 1)) + 2 * D) ∧
      ∀ s, s ∈ ss → Z.run prog s = goal
  | [], _ => ⟨[], Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: ss, hs => by
    obtain ⟨p0, h0, e0⟩ := gather range closed near ss fun s h => hs s (List.mem_cons_of_mem _ h)
    have xa := hs a (List.mem_cons_self _ _)
    have xg : X goal := by
      obtain ⟨w, _, e⟩ := near a xa
      rw [← e]
      exact run_stays closed w xa
    -- The list so far takes `a` somewhere. Bring this position and the goal together.
    have xb := run_stays closed p0 xa
    obtain ⟨w, hw, ew⟩ := near _ xb
    obtain ⟨w', hw', aw, ew'⟩ := make_active (Z := Z) w (Z.run p0 a)
    obtain ⟨p1, h1, e1⟩ := meet range closed D w' (Nat.le_trans hw' hw) xb aw
    rw [ew', ew] at e1
    -- Then go back to the goal.
    obtain ⟨p2, h2, e2⟩ := near _ (run_stays closed p1 xg)
    refine ⟨p0 ++ (p1 ++ p2), ?_, fun s h => ?_⟩
    · rw [List.length_append, List.length_append, List.length_cons, Nat.succ_mul ss.length]
      omega
    · rw [run_append, run_append]
      rcases List.mem_cons.1 h with e | h
      · rw [e, e1, e2]
      · rw [e0 s h, e2]

end Meet

/-- **One list of pushes solves a sliding puzzle from every position.** The puzzle has finitely
many positions, and the list `all` names them. Every number takes values in a range of length `B`.
From every position the goal can be reached with at most `D` pushes. Then there is one fixed list
of pushes that ends at the goal from every position. If there are `N` positions, then the list has
at most `N (B D (D + 1) / 2 + D)` pushes. -/
theorem one_program (Z : Sliding I M) (all : List (I → Int))
    (closed : ∀ m s, s ∈ all → Z.push m s ∈ all) {B D : Nat}
    (range : ∀ i, ∃ lo : Int, ∀ s, s ∈ all → lo ≤ s i ∧ s i ≤ lo + B) (goal : I → Int)
    (near : ∀ s, s ∈ all → ∃ w : List M, w.length ≤ D ∧ Z.run w s = goal) :
    ∃ prog : List M, 2 * prog.length ≤ all.length * (B * (D * (D + 1)) + 2 * D) ∧
      ∀ s, s ∈ all → Z.run prog s = goal :=
  gather (X := fun s => s ∈ all) range closed near all fun _ h => h

/-! ### Pieces that slide in a box -/

open Classical in
/-- The position `s` with the number `i` set to `v`. -/
noncomputable def put (s : I → Int) (i : I) (v : Int) : I → Int := fun j => if j = i then v else s j

/-- All positions whose numbers are between `0` and `B`, for a list of names. -/
noncomputable def boards (B : Nat) : List I → List (I → Int)
  | [] => [fun _ => 0]
  | i :: l => (boards B l).bind fun x => (List.range (B + 1)).map fun n : Nat => put x i n

theorem boards_complete (B : Nat) : ∀ (l : List I) (s : I → Int), (∀ i, i ∉ l → s i = 0) →
    (∀ i, 0 ≤ s i ∧ s i ≤ B) → s ∈ boards B l
  | [], s, h, _ => by
    have e : s = fun _ => 0 := funext fun i => h i (List.not_mem_nil _)
    rw [e]
    exact List.mem_cons_self _ _
  | i :: l, s, h, box => by
    refine List.mem_bind.2 ⟨put s i 0, boards_complete B l _ (fun j hj => ?_) (fun j => ?_),
      List.mem_map.2 ⟨(s i).toNat, List.mem_range.2 ?_, ?_⟩⟩
    · by_cases e : j = i
      · exact if_pos e
      · rw [show put s i 0 j = s j from if_neg e]
        exact h j fun m => (List.mem_cons.1 m).elim e hj
    · by_cases e : j = i
      · rw [show put s i 0 j = 0 from if_pos e]
        omega
      · rw [show put s i 0 j = s j from if_neg e]
        exact box j
    · have h1 := box i
      have h2 := Int.toNat_of_nonneg h1.1
      omega
    · funext j
      by_cases e : j = i
      · rw [e, show put (put s i 0) i _ i = _ from if_pos rfl]
        exact Int.toNat_of_nonneg (box i).1
      · rw [show put (put s i 0) i _ j = put s i 0 j from if_neg e]
        exact if_neg e

/-- The puzzle with the legal positions `L`. The way of a push is free if the new position is
legal. -/
def board (shift : M → I → Int) (L : (I → Int) → Prop) : Sliding I M where
  shift := shift
  free m s := L fun i => s i + shift m i

section Board

variable {shift : M → I → Int} {L : (I → Int) → Prop}

theorem board_legal (m : M) {s : I → Int} (h : L s) : L ((board shift L).push m s) := by
  unfold Sliding.push
  split
  · assumption
  · exact h

/-- A push that can be taken back. -/
theorem board_back {m m' : M} (back : ∀ i, shift m' i = - shift m i) {s : I → Int} (h : L s) :
    ∃ w : List M, (board shift L).run w ((board shift L).push m s) = s := by
  by_cases e : (board shift L).push m s = s
  · exact ⟨[], e⟩
  · refine ⟨[m'], ?_⟩
    have same : (fun i => (board shift L).push m s i + shift m' i) = s := by
      funext i
      rw [push_shift e i, back i]
      show s i + shift m i + - shift m i = s i
      omega
    show (board shift L).push m' ((board shift L).push m s) = s
    unfold Sliding.push
    rw [if_pos]
    · exact same
    · show L fun i => (board shift L).push m s i + shift m' i
      rw [same]
      exact h

end Board

open Classical in
/-- Finitely many positions need only finitely many pushes. -/
theorem far {Z : Sliding I M} (goal : I → Int) : ∀ ss : List (I → Int), ∃ D, ∀ s, s ∈ ss →
    (∃ w, Z.run w s = goal) → ∃ w : List M, w.length ≤ D ∧ Z.run w s = goal
  | [] => ⟨0, fun _ h => absurd h (List.not_mem_nil _)⟩
  | a :: ss => by
    obtain ⟨D, h⟩ := far goal ss
    by_cases c : ∃ w, Z.run w a = goal
    · obtain ⟨w, hw⟩ := c
      refine ⟨D + w.length, fun s hs ways => ?_⟩
      rcases List.mem_cons.1 hs with e | hs
      · exact ⟨w, by omega, by rw [e, hw]⟩
      · obtain ⟨v, hv, ev⟩ := h s hs ways
        exact ⟨v, by omega, ev⟩
    · refine ⟨D, fun s hs ways => ?_⟩
      rcases List.mem_cons.1 hs with e | hs
      · exact absurd (e ▸ ways) c
      · exact h s hs ways

open Classical in
/-- **Every sliding puzzle in a box can be solved with closed eyes.** Finitely many pieces slide in
a finite box, in any number of directions. Any set of positions may be legal. A push may shift one
piece or several pieces together, by any fixed amount, and every push can be taken back. Then
there is for every goal one fixed list of pushes that ends at the goal from every legal position
from which the goal can be reached. -/
theorem sliding_puzzle (names : List I) (complete : ∀ i, i ∈ names) {B : Nat}
    (L : (I → Int) → Prop) (box : ∀ s, L s → ∀ i, 0 ≤ s i ∧ s i ≤ B) (shift : M → I → Int)
    (back : ∀ m, ∃ m', ∀ i, shift m' i = - shift m i) (goal : I → Int) :
    ∃ prog : List M, ∀ s, L s → (∃ w, (board shift L).run w s = goal) →
      (board shift L).run prog s = goal := by
  obtain ⟨D, near⟩ := far (Z := board shift L) goal (boards B names)
  have known : ∀ s, L s → s ∈ boards B names := fun s h =>
    boards_complete B names s (fun i hi => absurd (complete i) hi) (box s h)
  -- All legal positions from which the goal can be reached.
  obtain ⟨prog, _, h⟩ := gather (Z := board shift L) (B := B) (D := D) (goal := goal)
    (X := fun s => L s ∧ ∃ w, (board shift L).run w s = goal)
    (fun i => ⟨0, fun s hs => by have := box s hs.1 i; omega⟩)
    (fun m s hs => by
      obtain ⟨l, w, hw⟩ := hs
      obtain ⟨m', hm⟩ := back m
      obtain ⟨v, hv⟩ := board_back (m := m) hm l
      exact ⟨board_legal m l, v ++ w, by rw [run_append, hv, hw]⟩)
    (fun s hs => near s (known s hs.1) hs.2)
    ((boards B names).filter fun s => decide (L s ∧ ∃ w, (board shift L).run w s = goal))
    (fun s hs => of_decide_eq_true (List.mem_filter.1 hs).2)
  exact ⟨prog, fun s l ways => h s (List.mem_filter.2 ⟨known s l, decide_eq_true ⟨l, ways⟩⟩)⟩

/-- A puzzle that is moved by turns cannot be solved like this. A turn, like a turn of the Rubik's
Cube, takes different positions to different positions. So no list of turns brings two different
positions to the same position. -/
theorem turns_keep_apart {X : Type} : ∀ (turns : List (X → X)),
    (∀ f, f ∈ turns → ∀ x y, f x = f y → x = y) → ∀ {x y : X},
    turns.foldl (fun x f => f x) x = turns.foldl (fun x f => f x) y → x = y
  | [], _, _, _, h => h
  | f :: turns, one, x, y, h =>
    one f (List.mem_cons_self _ _) x y
      (turns_keep_apart turns (fun g hg => one g (List.mem_cons_of_mem _ hg)) h)

end SlideBlind

#print axioms SlideBlind.meet
#print axioms SlideBlind.one_program
#print axioms SlideBlind.sliding_puzzle
#print axioms SlideBlind.turns_keep_apart
