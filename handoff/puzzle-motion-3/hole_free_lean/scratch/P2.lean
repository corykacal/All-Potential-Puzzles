-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.

/-! ## Any number of blocks -/

/-- A block of cells of one board: some rows of the bar `x` crossed with some columns of the bar
`y`. Rows and columns may be intervals or any other sets. -/
structure Block (I : Type) where
  x : I
  y : I
  ne : x ≠ y
  rows : Nat → Prop
  cols : Nat → Prop

/-- The cell `(a, b)` of the board between `i` and `j` belongs to the block. -/
def Block.Covers (B : Block I) (i j : I) (a b : Nat) : Prop :=
  (i = B.x ∧ j = B.y ∧ B.rows a ∧ B.cols b) ∨ (i = B.y ∧ j = B.x ∧ B.rows b ∧ B.cols a)

/-- The position `w` of the slider of the block is allowed in the pose `p` of the other bars. -/
def Block.Free (B : Block I) (w : Nat) (p : I → Nat) : Prop :=
  w = 0 ∧ ¬ B.rows (p B.x) ∨ w = 1 ∧ ¬ B.cols (p B.y)

/-- **The machine with sliders.** All cells of the blocks are opened. Each block `k` gets a new bar
with the positions 0 and 1. At 0 it keeps the first bar of the block out of its rows, at 1 it
keeps the second bar out of its columns. -/
def slide (M : Machine I) (B : K → Block I) : Machine (I ⊕ K) where
  top
    | .inl i => M.top i
    | .inr _ => 1
  ok
    | .inl i, .inl j => fun a b => M.ok i j a b ∨ ∃ k, (B k).Covers i j a b
    | .inr k, .inl i => fun w a => (i = (B k).x → w = 0 → ¬ (B k).rows a) ∧
        (i = (B k).y → w = 1 → ¬ (B k).cols a)
    | .inl _, .inr _ => fun _ _ => True
    | .inr _, .inr _ => fun _ _ => True

/-- The pose with the old bars at `y` and the sliders at `w`. -/
def join (y : I → Nat) (w : K → Nat) : I ⊕ K → Nat
  | .inl i => y i
  | .inr k => w k

/-- What a player sees: the old bars. -/
def shown (p : I ⊕ K → Nat) : I → Nat := fun i => p (.inl i)

section Family

variable {M : Machine I} {B : K → Block I}

/-- The conditions on the old bars after the cells of the blocks are opened. -/
def Base (M : Machine I) (B : K → Block I) (p : I → Nat) : Prop :=
  (∀ i, p i ≤ M.top i) ∧ ∀ i j, i ≠ j → M.ok i j (p i) (p j) ∨ ∃ k, (B k).Covers i j (p i) (p j)

theorem slide_legal (p : I ⊕ K → Nat) :
    (slide M B).Legal p ↔ Base M B (shown p) ∧ ∀ k, (B k).Free (p (.inr k)) (shown p) := by
  constructor
  · intro h
    refine ⟨⟨fun i => h.low (.inl i), fun i j ne => h.fit (.inl i) (.inl j)
      (fun e => ne (Sum.inl.inj e))⟩, fun k => ?_⟩
    have l : p (.inr k) ≤ 1 := h.low (.inr k)
    have a := (h.fit (.inr k) (.inl (B k).x) (fun e => nomatch e)).1 rfl
    have b := (h.fit (.inr k) (.inl (B k).y) (fun e => nomatch e)).2 rfl
    have : p (.inr k) = 0 ∨ p (.inr k) = 1 := by omega
    exact this.imp (fun e => ⟨e, a e⟩) fun e => ⟨e, b e⟩
  · rintro ⟨⟨l, f⟩, s⟩
    constructor
    · rintro (i | k)
      · exact l i
      · show p (.inr k) ≤ 1
        rcases s k with h | h <;> omega
    · rintro (i | k) (j | k') ne
      · exact f i j fun e => ne (congrArg Sum.inl e)
      · trivial
      · refine ⟨fun e z r => ?_, fun e z r => ?_⟩
        · subst e
          rcases s k with h | h
          · exact h.2 r
          · omega
        · subst e
          rcases s k with h | h
          · omega
          · exact h.2 r
      · trivial

/-- The cells of every block are closed in `M`. Only cells of the board count. -/
def Shut (M : Machine I) (B : K → Block I) : Prop :=
  ∀ k a b, a ≤ M.top (B k).x → b ≤ M.top (B k).y → (B k).rows a → (B k).cols b →
    ¬ (M.ok (B k).x (B k).y a b ∧ M.ok (B k).y (B k).x b a)

/-- The old machine is the opened one without the poses that lie in a block. -/
theorem old_legal (shut : Shut M B) (p : I → Nat) : M.Legal p ↔
    Base M B p ∧ ∀ k, ¬ ((B k).rows (p (B k).x) ∧ (B k).cols (p (B k).y)) := by
  constructor
  · intro h
    exact ⟨⟨h.low, fun i j ne => .inl (h.fit i j ne)⟩, fun k ⟨r, c⟩ =>
      shut k _ _ (h.low _) (h.low _) r c ⟨h.fit _ _ (B k).ne, h.fit _ _ (Ne.symm (B k).ne)⟩⟩
  · rintro ⟨⟨l, f⟩, n⟩
    refine ⟨l, fun i j ne => (f i j ne).resolve_right ?_⟩
    rintro ⟨k, ⟨rfl, rfl, r, c⟩ | ⟨rfl, rfl, r, c⟩⟩
    · exact n k ⟨r, c⟩
    · exact n k ⟨r, c⟩

/-- Only the sliders in `L` are in use. The others rest at 0 and their blocks are closed. -/
def Stage (M : Machine I) (B : K → Block I) (L : K → Prop) (p : I ⊕ K → Nat) : Prop :=
  Base M B (shown p) ∧ ∀ k, (L k ∧ (B k).Free (p (.inr k)) (shown p)) ∨ (¬ L k ∧ p (.inr k) = 0 ∧
    ¬ ((B k).rows (shown p (B k).x) ∧ (B k).cols (shown p (B k).y)))

theorem inl_ne {i : I} {k : K} : (.inl i : I ⊕ K) ≠ .inr k := fun e => nomatch e

theorem shown_put [DecidableEq I] [DecidableEq K] (k : K) (a : Nat) (p : I ⊕ K → Nat) :
    shown (put (.inr k) a p) = shown p := by
  funext i
  show put (.inr k) a p (.inl i) = p (.inl i)
  exact put_other inl_ne _ _

/-- One more slider. -/
theorem stage_adds [DecidableEq I] [DecidableEq K] {L : K → Prop} {k : K} (new : ¬ L k) :
    Adds (Stage M B fun l => l = k ∨ L l) (Stage M B L) (.inr k) (.inl (B k).x) (.inl (B k).y)
      (B k).rows (B k).cols fun p => Base M B (shown p) ∧ ∀ l, l ≠ k →
        ((L l ∧ (B l).Free (p (.inr l)) (shown p)) ∨ (¬ L l ∧ p (.inr l) = 0 ∧
          ¬ ((B l).rows (shown p (B l).x) ∧ (B l).cols (shown p (B l).y)))) where
  hx := fun e => nomatch e
  hy := fun e => nomatch e
  xy := fun e => (B k).ne (Sum.inl.inj e)
  blind p a := by
    rw [shown_put]
    refine and_congr_right fun _ => forall_congr' fun l => forall_congr' fun ne => ?_
    rw [put_other fun e => ne (Sum.inr.inj e)]
  new p := by
    constructor
    · rintro ⟨b, h⟩
      refine ⟨⟨b, fun l ne => ?_⟩, ?_⟩
      · rcases h l with ⟨c, d⟩ | ⟨c, d⟩
        · exact .inl ⟨c.resolve_left ne, d⟩
        · exact .inr ⟨fun z => c (.inr z), d⟩
      · rcases h k with ⟨_, d⟩ | ⟨c, _⟩
        · exact d
        · exact absurd (.inl rfl) c
    · rintro ⟨⟨b, h⟩, d⟩
      refine ⟨b, fun l => ?_⟩
      by_cases e : l = k
      · subst e; exact .inl ⟨.inl rfl, d⟩
      · rcases h l e with ⟨c, d⟩ | ⟨c, d⟩
        · exact .inl ⟨.inr c, d⟩
        · exact .inr ⟨fun z => z.elim e c, d⟩
  old p := by
    constructor
    · rintro ⟨b, h⟩
      refine ⟨⟨b, fun l _ => h l⟩, ?_⟩
      rcases h k with ⟨c, _⟩ | ⟨_, d⟩
      · exact absurd c new
      · exact d
    · rintro ⟨⟨b, h⟩, d⟩
      refine ⟨b, fun l => ?_⟩
      by_cases e : l = k
      · subst e; exact .inr ⟨new, d⟩
      · exact h l e

open Classical in
/-- The sliders in `L` are put to 0. -/
noncomputable def clear (L : K → Prop) (p : I ⊕ K → Nat) : I ⊕ K → Nat
  | .inl i => p (.inl i)
  | .inr k => if L k then 0 else p (.inr k)

theorem clear_in {L : K → Prop} {k : K} (h : L k) (p : I ⊕ K → Nat) : clear L p (.inr k) = 0 :=
  if_pos h

theorem clear_out {L : K → Prop} {k : K} (h : ¬ L k) (p : I ⊕ K → Nat) :
    clear L p (.inr k) = p (.inr k) := if_neg h

/-- A table stands in for itself. -/
theorem same_refl (A : Table X) : Same A A fun x => x := by
  have e : ∀ (a : List X) {x y}, Walk A x a y → seen (fun x => x) x a = a := by
    intro a
    induction a with
    | nil => intro _ _ _; rfl
    | cons y a ih =>
      intro x z w
      cases w with
      | move _ m w =>
        rw [seen_new (r := fun x => x) fun e => A.irr (by rw [show y = x from e] at m; exact m), ih w]
  exact {
    fit := fun o => o
    fill := fun y o => ⟨y, o, rfl⟩
    play := fun w => by rw [e _ w]; exact w
    lift := fun {x y w} _ _ k => ⟨w, k, e _ k⟩
    loops := fun h k => by rw [e _ h, e _ k] }

/-- All sliders in a list can be added one after the other. -/
theorem stage_same [DecidableEq I] [DecidableEq K] (M : Machine I) (B : K → Block I) :
    ∀ L : List K, Same (poses (Stage M B (· ∈ L))) (poses (Stage M B fun _ => False))
      (clear (· ∈ L))
  | [] => by
    have e : (clear fun k : K => k ∈ ([] : List K)) = fun p : I ⊕ K → Nat => p := by
      funext p j
      cases j with
      | inl i => rfl
      | inr k => exact clear_out (List.not_mem_nil k) p
    have e' : (fun k : K => k ∈ ([] : List K)) = fun _ => False :=
      funext fun k => propext ⟨List.not_mem_nil k, False.elim⟩
    rw [e, e']
    exact same_refl _
  | k :: L => by
    have ih := stage_same M B L
    by_cases h : k ∈ L
    · have e : (fun l : K => l ∈ k :: L) = fun l => l ∈ L := funext fun l => propext
        ⟨fun m => by cases m with
          | head => exact h
          | tail _ m => exact m, .tail _⟩
      rw [e]; exact ih
    · have e : (fun l : K => l ∈ k :: L) = fun l => l = k ∨ l ∈ L := funext fun l => propext
        List.mem_cons
      have e' : clear (fun l : K => l = k ∨ l ∈ L) = fun p : I ⊕ K → Nat =>
          clear (· ∈ L) (put (.inr k) 0 p) := by
        funext p j
        cases j with
        | inl i =>
          show p (.inl i) = put (.inr k) 0 p (.inl i)
          exact (put_other inl_ne _ _).symm
        | inr l =>
          by_cases c : l = k
          · subst c; rw [clear_in (.inl rfl), clear_out h, put_same]
          · by_cases d : l ∈ L
            · rw [clear_in (.inr d), clear_in d]
            · rw [clear_out (fun z => z.elim c d), clear_out d, put_other fun e => c (Sum.inr.inj e)]
      rw [e, e']
      exact (stage_adds h).tight.same.comp ih

/-- Bars that always rest at 0 can be left out. -/
theorem rest_tight (P : (I ⊕ K → Nat) → Prop) (Q : (I → Nat) → Prop)
    (h : ∀ p, P p ↔ Q (shown p) ∧ ∀ k, p (.inr k) = 0) : Tight (poses P) (poses Q) shown := by
  have full : ∀ {y}, Q y → Over (poses P) shown y (join y fun _ => 0) := fun {y} o =>
    ⟨(h _).2 ⟨o, fun _ => rfl⟩, rfl⟩
  have shape : ∀ {y p}, Over (poses P) shown y p → p = join y fun _ => 0 := by
    rintro y p ⟨o, rfl⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact ((h p).1 o).2 k
  have down : ∀ {p q : I ⊕ K → Nat} {j}, P p → P q → Slide j p q →
      ∃ i, j = .inl i ∧ Slide i (shown p) (shown q) := by
    intro p q j hp hq m
    cases j with
    | inl i => exact ⟨i, rfl, m.one, fun l ne => m.rest _ fun e => ne (Sum.inl.inj e)⟩
    | inr k =>
      have := m.one
      have := ((h p).1 hp).2 k
      have := ((h q).1 hq).2 k
      omega
  have up : ∀ {y z : I → Nat} {i}, Slide i y z → Slide (.inl i) (join y fun _ : K => 0)
      (join z fun _ => 0) := by
    intro y z i m
    refine ⟨m.one, fun j ne => ?_⟩
    cases j with
    | inl l => exact m.rest l fun e => ne (congrArg Sum.inl e)
    | inr k => rfl
  exact {
    fit := fun o => ((h _).1 o).1
    move := fun o o' ⟨j, m⟩ => by
      obtain ⟨i, _, m⟩ := down o o' m
      exact .inr ⟨i, m⟩
    down := fun o1 o2 o3 o4 ⟨i, j, ne, m1, m2, m3, m4⟩ => by
      obtain ⟨i', rfl, n1⟩ := down o1 o2 m1
      obtain ⟨j', rfl, n2⟩ := down o2 o3 m2
      obtain ⟨j2, e2, n3⟩ := down o1 o4 m3
      obtain ⟨i2, e1, n4⟩ := down o4 o3 m4
      obtain rfl := Sum.inl.inj e1
      obtain rfl := Sum.inl.inj e2
      exact .inr (.inr ⟨i', j', fun e => ne (congrArg Sum.inl e), n1, n2, n3, n4⟩)
    fiber := fun y o => .point (full o) fun p hp => shape hp
    edge := fun o o' ⟨i, m⟩ => ⟨_, _, full o, full o', _, up m⟩
    ladder := fun {y y' x x' z z'} _ c d => by
      obtain rfl := (shape c.start).trans (shape d.start).symm
      obtain rfl := (shape c.stop).trans (shape d.stop).symm
      exact .refl c
    up := fun o1 o2 o3 o4 ⟨i, j, ne, m1, m2, m3, m4⟩ => ⟨_, _, _, _, full o1, full o2, full o3,
      full o4, _, _, fun e => ne (Sum.inl.inj e), up m1, up m2, up m3, up m4⟩ }

/-- **The block lemma.** Take any machine of bars with pair rules and any finite family of blocks
of closed cells. Open the blocks and add one slider with two positions for each of them. The new
machine plays the old one through the old bars: the same visible poses, joined hidden poses over
each, every visible play from every setting of the sliders without an extra visible step, and two
plays are of the same kind exactly when they show plays of the same kind. -/
theorem block_lemma (M : Machine I) (B : K → Block I) (all : List K) (every : ∀ k, k ∈ all)
    (shut : Shut M B) : Same (table (slide M B)) (table M) shown := by
  have := Classical.typeDecidableEq I
  have := Classical.typeDecidableEq K
  have h1 := stage_same M B all
  have h2 := (rest_tight (Stage M B fun _ => False) M.Legal fun p => by
    rw [old_legal shut]
    constructor
    · rintro ⟨b, h⟩
      exact ⟨⟨b, fun k => ((h k).resolve_left fun z => z.1).2.2⟩,
        fun k => ((h k).resolve_left fun z => z.1).2.1⟩
    · rintro ⟨⟨b, n⟩, h⟩
      exact ⟨b, fun k => .inr ⟨id, h k, n k⟩⟩).same
  have e : Stage M B (· ∈ all) = (slide M B).Legal := funext fun p => propext <| by
    rw [slide_legal]
    refine and_congr_right fun _ => forall_congr' fun k => ?_
    exact ⟨fun h => (h.resolve_right fun z => z.1 (every k)).2, fun h => .inl ⟨every k, h⟩⟩
  rw [e] at h1
  exact h1.comp h2

/-- **One block.** Two bars `x` and `y` of any machine, a set of rows and a set of columns, for
example two intervals, all whose common cells are closed. One slider with two positions replaces
the block. -/
theorem one_block (M : Machine I) {x y : I} (ne : x ≠ y) (rows cols : Nat → Prop)
    (shut : ∀ a b, a ≤ M.top x → b ≤ M.top y → rows a → cols b → ¬ (M.ok x y a b ∧ M.ok y x b a)) :
    Same (table (slide M fun _ : Unit => ⟨x, y, ne, rows, cols⟩)) (table M) shown :=
  block_lemma M _ [()] (fun _ => .head _) fun _ => shut

end Family
