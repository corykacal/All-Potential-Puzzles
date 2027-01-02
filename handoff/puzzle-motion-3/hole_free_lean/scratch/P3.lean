-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## No position of the sliders is a trap -/

/-- Two poses that differ by one step of one bar lie outside a block. Then both miss its rows or
both miss its columns. -/
theorem one_side {U V : Nat → Prop} {x y i : I} {p q : I → Nat} (xy : x ≠ y) (m : Slide i p q)
    (k : ¬ (U (p x) ∧ V (p y))) (k' : ¬ (U (q x) ∧ V (q y))) :
    (¬ U (p x) ∧ ¬ U (q x)) ∨ (¬ V (p y) ∧ ¬ V (q y)) := by
  by_cases c : i = x
  · subst c
    have : q y = p y := m.rest y (Ne.symm xy)
    rw [this] at k' ⊢
    by_cases v : V (p y)
    · exact .inl ⟨fun u => k ⟨u, v⟩, fun u => k' ⟨u, v⟩⟩
    · exact .inr ⟨v, v⟩
  · have : q x = p x := m.rest x (Ne.symm c)
    rw [this] at k' ⊢
    by_cases u : U (p x)
    · exact .inr ⟨fun v => k ⟨u, v⟩, fun v => k' ⟨u, v⟩⟩
    · exact .inl ⟨u, u⟩

/-- **Every visible step is available from every setting of the sliders.** There is a setting `w`
that allows the step. The sliders can go there one at a time in any order, each with at most one
move: every setting `v` between the present one and `w` is legal. -/
theorem every_step {M : Machine I} {B : K → Block I} (shut : Shut M B) {p : I ⊕ K → Nat}
    (o : (slide M B).Legal p) {q : I → Nat} (o' : M.Legal q) {i : I} (m : Slide i (shown p) q) :
    ∃ w : K → Nat, (∀ v : K → Nat, (∀ k, v k = p (.inr k) ∨ v k = w k) →
        (slide M B).Legal (join (shown p) v)) ∧
      (slide M B).Legal (join q w) ∧ Slide (.inl i) (join (shown p) w) (join q w) := by
  obtain ⟨b, f⟩ := (slide_legal p).1 o
  obtain ⟨b', f'⟩ := (old_legal shut q).1 o'
  have each : ∀ k, ∃ c, (B k).Free c (shown p) ∧ (B k).Free c q := by
    intro k
    have k1 : ¬ ((B k).rows (shown p (B k).x) ∧ (B k).cols (shown p (B k).y)) := fun ⟨u, v⟩ =>
      (f k).elim (fun h => h.2 u) fun h => h.2 v
    rcases one_side (B k).ne m k1 (f' k) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, .inl ⟨rfl, h1⟩, .inl ⟨rfl, h2⟩⟩
    · exact ⟨1, .inr ⟨rfl, h1⟩, .inr ⟨rfl, h2⟩⟩
  refine ⟨fun k => Classical.choose (each k), fun v hv => ?_, ?_, m.one, fun j ne => ?_⟩
  · refine (slide_legal _).2 ⟨b, fun k => ?_⟩
    show (B k).Free (v k) (shown p)
    rcases hv k with h | h
    · rw [h]; exact f k
    · rw [h]; exact (Classical.choose_spec (each k)).1
  · exact (slide_legal _).2 ⟨b', fun k => (Classical.choose_spec (each k)).2⟩
  · cases j with
    | inl l => exact m.rest l fun e => ne (congrArg Sum.inl e)
    | inr k => rfl

/-! ## Boards in one piece -/

/-- The cell `(a, b)` of the board between the bars `i` and `j` is closed. Its row `a` is a position
of `i` and its column `b` is a position of `j`. -/
def Closed (M : Machine I) (i j : I) (a b : Nat) : Prop :=
  a ≤ M.top i ∧ b ≤ M.top j ∧ ¬ (M.ok i j a b ∧ M.ok j i b a)

/-- The cell lies in the first or last row or in the first or last column. -/
def Rim (M : Machine I) (i j : I) (a b : Nat) : Prop :=
  a = 0 ∨ a = M.top i ∨ b = 0 ∨ b = M.top j

/-- Two cells share a side. -/
def Beside (a b a' b' : Nat) : Prop :=
  (a' = a ∧ (b' = b + 1 ∨ b = b' + 1)) ∨ (b' = b ∧ (a' = a + 1 ∨ a = a' + 1))

/-- The closed cell reaches the rim of its board through closed cells that share sides. -/
inductive Attached (M : Machine I) (i j : I) : Nat → Nat → Prop
  | rim {a b} : Closed M i j a b → Rim M i j a b → Attached M i j a b
  | next {a b a' b'} : Closed M i j a b → Beside a b a' b' → Attached M i j a' b' →
      Attached M i j a b

/-- A closed cell of a loose piece of wall, an island. -/
def Loose (M : Machine I) (i j : I) (a b : Nat) : Prop := Closed M i j a b ∧ ¬ Attached M i j a b

/-- No board has a loose cell: every closed cell of every board between two bars reaches the rim
through closed cells. -/
def OnePiece (M : Machine I) : Prop := ∀ i j, i ≠ j → ∀ a b, Closed M i j a b → Attached M i j a b

section Pieces

variable {M : Machine I} {B : K → Block I} {i j : I} {a b : Nat}

theorem Closed.swap (h : Closed M i j a b) : Closed M j i b a :=
  ⟨h.2.1, h.1, fun k => h.2.2 ⟨k.2, k.1⟩⟩

theorem Attached.closed (h : Attached M i j a b) : Closed M i j a b := by cases h <;> assumption

theorem Attached.swap (h : Attached M i j a b) : Attached M j i b a := by
  induction h with
  | rim c r => exact .rim c.swap (by unfold Rim at *; omega)
  | next c s _ ih => exact .next c.swap (by unfold Beside at *; omega) ih

theorem Loose.swap (h : Loose M i j a b) : Loose M j i b a := ⟨h.1.swap, fun k => h.2 k.swap⟩

/-- A loose cell lies in an inner row and an inner column. -/
theorem Loose.inner (h : Loose M i j a b) : (1 ≤ a ∧ a < M.top i) ∧ 1 ≤ b ∧ b < M.top j := by
  have n : ¬ Rim M i j a b := fun r => h.2 (.rim h.1 r)
  have := h.1.1; have := h.1.2.1
  unfold Rim at n; omega

/-- A full row of closed cells is attached. -/
theorem full_row (h : ∀ c, c ≤ M.top j → Closed M i j a c) : ∀ b, b ≤ M.top j → Attached M i j a b
  | 0, l => .rim (h 0 l) (.inr (.inr (.inl rfl)))
  | b + 1, l => .next (h _ l) (.inl ⟨rfl, .inr rfl⟩) (full_row h b (by omega))

/-- **Open all loose cells and nothing else, then no cell is loose.** The blocks consist of loose
cells and contain all of them. The boards of the sliders have all their closed cells on the
rim. -/
theorem slide_onePiece (inside : ∀ k a b, a ≤ M.top (B k).x → b ≤ M.top (B k).y → (B k).rows a →
      (B k).cols b → Loose M (B k).x (B k).y a b)
    (cover : ∀ i j a b, i ≠ j → Loose M i j a b → ∃ k, (B k).Covers i j a b) :
    OnePiece (slide M B) := by
  -- a cell of a block is loose, seen from both sides
  have loose : ∀ {i j a b}, a ≤ M.top i → b ≤ M.top j → (∃ k, (B k).Covers i j a b) →
      Loose M i j a b := by
    rintro i j a b la lb ⟨k, ⟨rfl, rfl, r, c⟩ | ⟨rfl, rfl, r, c⟩⟩
    · exact inside k a b la lb r c
    · exact (inside k b a lb la r c).swap
  have keep : ∀ {i j a b}, Attached M i j a b → Closed (slide M B) (.inl i) (.inl j) a b := by
    intro i j a b h
    obtain ⟨la, lb, n⟩ := h.closed
    refine ⟨la, lb, fun ⟨h1, h2⟩ => n ⟨h1.resolve_right fun z => (loose la lb z).2 h,
      h2.resolve_right fun z => (loose lb la z).2 h.swap⟩⟩
  have lift : ∀ {i j a b}, Attached M i j a b → Attached (slide M B) (.inl i) (.inl j) a b := by
    intro i j a b h
    induction h with
    | rim c r => exact .rim (keep (.rim c r)) r
    | next c s k ih => exact .next (keep (.next c s k)) s ih
  rintro (i | k) (j | l) ne a b h
  · have ne : i ≠ j := fun e => ne (congrArg Sum.inl e)
    refine lift (Classical.byContradiction fun n => ?_)
    have c : Closed M i j a b := ⟨h.1, h.2.1, fun z => h.2.2 ⟨.inl z.1, .inl z.2⟩⟩
    exact h.2.2 ⟨.inr (cover i j a b ne ⟨c, n⟩), .inr (cover j i b a (Ne.symm ne) (Loose.swap ⟨c, n⟩))⟩
  · have : b ≤ 1 := h.2.1
    exact .rim h (by show a = 0 ∨ a = _ ∨ b = 0 ∨ b = 1; omega)
  · have : a ≤ 1 := h.1
    exact .rim h (by show a = 0 ∨ a = 1 ∨ b = 0 ∨ b = _; omega)
  · exact absurd ⟨trivial, trivial⟩ h.2.2

end Pieces

/-! ## Every machine without loose walls -/

section Count

variable {n : Nat}

/-- The numbers below `n`. -/
def fins (n : Nat) : List (Fin n) :=
  (List.range n).pmap Fin.mk fun _ h => List.mem_range.1 h

theorem mem_fins (i : Fin n) : i ∈ fins n :=
  List.mem_pmap.2 ⟨i.val, List.mem_range.2 i.isLt, rfl⟩

/-- The sum of `f i` over the numbers below `n`. -/
def sum (n : Nat) (f : Fin n → Nat) : Nat := (fins n).foldr (fun i s => f i + s) 0

theorem length_bind_le {α β : Type} (g : α → List β) (f : α → Nat) (h : ∀ a, (g a).length ≤ f a) :
    ∀ l : List α, (l.bind g).length ≤ l.foldr (fun i s => f i + s) 0
  | [] => Nat.le_refl _
  | a :: l => by
    have := length_bind_le g f h l
    have := h a
    rw [List.bind_cons, List.length_append]
    show _ ≤ f a + _
    omega

/-- The loose cells in row `a` of the board between `i` and `j`. -/
def line (M : Machine I) (i j : I) (ne : i ≠ j) (a : Nat) : Block I :=
  ⟨i, j, ne, fun c => c = a, Loose M i j a⟩

/-- The inner lines of the board between `i` and `j`, along its shorter side. -/
def shortLines (M : Machine (Fin n)) (i j : Fin n) : List (Block (Fin n)) :=
  if h : i.val < j.val then
    if M.top i ≤ M.top j then
      (List.range (M.top i - 1)).map fun a => line M i j (fun e => by subst e; omega) (a + 1)
    else (List.range (M.top j - 1)).map fun a => line M j i (fun e => by subst e; omega) (a + 1)
  else []

/-- The inner lines of all boards. -/
def innerLines (M : Machine (Fin n)) : List (Block (Fin n)) :=
  (fins n).bind fun i => (fins n).bind fun j => shortLines M i j

open Classical in
/-- The inner lines that contain loose cells. -/
noncomputable def looseLines (M : Machine (Fin n)) : List (Block (Fin n)) :=
  (innerLines M).filter fun B => decide (∃ b, B.cols b)

theorem innerLines_length (M : Machine (Fin n)) : (innerLines M).length ≤
    sum n fun i => sum n fun j => if i.val < j.val then min (M.top i) (M.top j) - 1 else 0 := by
  refine length_bind_le _ _ (fun i => length_bind_le _ _ (fun j => ?_) _) _
  unfold shortLines
  by_cases h : i.val < j.val
  · rw [dif_pos h, if_pos h]
    by_cases k : M.top i ≤ M.top j
    · rw [if_pos k, List.length_map, List.length_range]; omega
    · rw [if_neg k, List.length_map, List.length_range]; omega
  · rw [dif_neg h]; exact Nat.zero_le _

theorem looseLines_length (M : Machine (Fin n)) : (looseLines M).length ≤
    sum n fun i => sum n fun j => if i.val < j.val then min (M.top i) (M.top j) - 1 else 0 :=
  Nat.le_trans (List.length_filter_le _ _) (innerLines_length M)

/-- Every line in the list is a row of loose cells. -/
theorem looseLines_inside {M : Machine (Fin n)} {B : Block (Fin n)} (h : B ∈ looseLines M)
    {a b : Nat} (r : B.rows a) (c : B.cols b) : Loose M B.x B.y a b := by
  have h := (List.mem_filter.1 h).1
  obtain ⟨i, _, h⟩ := List.mem_bind.1 h
  obtain ⟨j, _, h⟩ := List.mem_bind.1 h
  unfold shortLines at h
  split at h
  · split at h
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 h
      obtain rfl : a = d + 1 := r
      exact c
    · obtain ⟨d, _, rfl⟩ := List.mem_map.1 h
      obtain rfl : a = d + 1 := r
      exact c
  · exact absurd h (List.not_mem_nil _)

theorem Block.Covers.swap {B : Block I} {i j : I} {a b : Nat} (h : B.Covers i j a b) :
    B.Covers j i b a := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact .inr ⟨h2, h1, h3, h4⟩
  · exact .inl ⟨h2, h1, h3, h4⟩

open Classical in
/-- Every loose cell lies in a line of the list. -/
theorem looseLines_cover {M : Machine (Fin n)} {i j : Fin n} {a b : Nat} (ne : i ≠ j)
    (h : Loose M i j a b) : ∃ B, B ∈ looseLines M ∧ B.Covers i j a b := by
  have main : ∀ {i j : Fin n} {a b : Nat}, i.val < j.val → Loose M i j a b →
      ∃ B, B ∈ looseLines M ∧ B.Covers i j a b := by
    intro i j a b lt h
    obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h.inner
    by_cases k : M.top i ≤ M.top j
    · refine ⟨line M i j (fun e => by subst e; omega) (a - 1 + 1), List.mem_filter.2 ⟨?_, ?_⟩,
        .inl ⟨rfl, rfl, by show a = a - 1 + 1; omega, ?_⟩⟩
      · refine List.mem_bind.2 ⟨i, mem_fins i, List.mem_bind.2 ⟨j, mem_fins j, ?_⟩⟩
        unfold shortLines
        rw [dif_pos lt, if_pos k]
        exact List.mem_map.2 ⟨a - 1, List.mem_range.2 (by omega), rfl⟩
      · exact decide_eq_true ⟨b, by show Loose M i j (a - 1 + 1) b; rw [show a - 1 + 1 = a by omega]; exact h⟩
      · show Loose M i j (a - 1 + 1) b; rw [show a - 1 + 1 = a by omega]; exact h
    · refine ⟨line M j i (fun e => by subst e; omega) (b - 1 + 1), List.mem_filter.2 ⟨?_, ?_⟩,
        .inr ⟨rfl, rfl, by show b = b - 1 + 1; omega, ?_⟩⟩
      · refine List.mem_bind.2 ⟨i, mem_fins i, List.mem_bind.2 ⟨j, mem_fins j, ?_⟩⟩
        unfold shortLines
        rw [dif_pos lt, if_neg k]
        exact List.mem_map.2 ⟨b - 1, List.mem_range.2 (by omega), rfl⟩
      · exact decide_eq_true ⟨a, by show Loose M j i (b - 1 + 1) a; rw [show b - 1 + 1 = b by omega]; exact h.swap⟩
      · show Loose M j i (b - 1 + 1) a; rw [show b - 1 + 1 = b by omega]; exact h.swap
  by_cases lt : i.val < j.val
  · exact main lt h
  · have : j.val < i.val := by
      have : i.val ≠ j.val := fun e => ne (Fin.ext e)
      omega
    obtain ⟨B, hB, c⟩ := main this h.swap
    exact ⟨B, hB, c.swap⟩

/-- The machine without loose walls: one slider for each inner line with loose cells. -/
noncomputable def attach (M : Machine (Fin n)) : Machine (Fin n ⊕ Fin (looseLines M).length) :=
  slide M (looseLines M).get

theorem attach_onePiece (M : Machine (Fin n)) : OnePiece (attach M) := by
  refine slide_onePiece (fun k a b _ _ r c => looseLines_inside (List.get_mem _ _ _) r c) ?_
  intro i j a b ne h
  obtain ⟨B, hB, c⟩ := looseLines_cover ne h
  obtain ⟨k, rfl⟩ := List.get_of_mem hB
  exact ⟨k, c⟩

theorem attach_same (M : Machine (Fin n)) : Same (table (attach M)) (table M) shown :=
  block_lemma M _ (fins _) mem_fins fun _ _ _ _ _ r c =>
    (looseLines_inside (List.get_mem _ _ _) r c).1.2.2

/-- **No machine needs loose walls.** Take any machine of `n` bars with pair rules. There is a
machine with the same bars and `k` further bars of two positions, in which no board between two
bars has a loose closed cell, and which plays the old machine through the old bars. The number `k`
is at most the number of inner lines of all boards, counted along the shorter side of each. -/
theorem attached_walls (M : Machine (Fin n)) : ∃ (k : Nat) (N : Machine (Fin n ⊕ Fin k)),
    k ≤ (sum n fun i => sum n fun j => if i.val < j.val then min (M.top i) (M.top j) - 1 else 0) ∧
    (∀ i, N.top (.inl i) = M.top i) ∧ (∀ s, N.top (.inr s) = 1) ∧ OnePiece N ∧
    Same (table N) (table M) shown :=
  ⟨_, attach M, looseLines_length M, fun _ => rfl, fun _ => rfl, attach_onePiece M, attach_same M⟩

end Count
