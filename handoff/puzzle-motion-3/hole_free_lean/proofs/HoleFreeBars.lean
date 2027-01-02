-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
One hidden slider in place of a loose wall.

Prepend `PairGates.lean` and `StandIn.lean`.

A machine is a family of bars. Each stands at a position 0, 1, ..., top, a step moves one bar by one,
and there is a rule for each pair of bars (`PairGates.Machine`). The board of two bars is the
rectangle of their positions, and a cell is closed when the rule of the pair forbids it. In the
note research/universal/hole_free_bars.md the boards are flat mazes. A closed cell is loose when it
cannot reach the rim of its board through closed cells that share sides. A loose wall would drop
out of the plate. `OnePiece` says that no board between two bars has a loose cell.

The table of a machine has its legal poses, its steps and its legal squares. A square consists of
steps of two different bars. Two plays are of the same kind when one becomes the other by undoing
steps at once and by going around legal squares the other way. `Same A B r` of StandIn.lean says
that `A` plays `B` through the reading `r`: the legal poses of `A` show exactly the legal poses of `B`,
silent moves join any two poses with the same view, plays show plays, every play of `B` can be
played between any two poses over its ends with no extra visible step, and two plays are of the
same kind exactly when they show plays of the same kind.

Proved here.

* `block_lemma`, `one_block`: take some rows of one board crossed with some columns, all closed. Rows
  and columns may be intervals or any other sets. Open these cells and add one bar with two
  positions. At 0 it keeps the first bar out of the rows, at 1 it keeps the second bar out of the
  columns. The new machine plays the old one. Any finite number of blocks, overlapping or in
  different boards, can be replaced at the same time.
* `every_step`: each visible step is available from each setting of the sliders after at most one
  move of each slider, in any order.
* `slide_loop`: the new machine has a play that cannot be contracted exactly when the old one has.
* `cover_walls`: if the blocks consist of loose cells and contain all loose cells then the new machine
  has no loose cell. `slide_onePiece` is this part alone.
* `attached_walls`: every machine of n bars has a twin without loose cells. The number of sliders is
  at most the number of inner lines of the boards, counted along the shorter side of each board.
  One slider for each of these lines that has a loose cell is enough (`attach_same`,
  `attach_onePiece`).
* `every_graph`, `every_graph_plain`: for every simple graph with n vertices, n at least 1, there is a
  machine with three visible bars of 3, 3n-1 and 3n-1 positions and n-1 sliders of two positions
  that has no loose cell and plays the graph.
* `two_bars_loop`: two bars have a play that cannot be contracted exactly when their board has an
  island, a closed cell that does not reach the rim through closed cells that share sides or corners.
  So a loose cell that touches other wall at a corner gives no loop.
* `bars_for_a_loop`: one bar never has a loop. Two bars without loose cells never have one
  (`two_bars`). Two bars with a loose cell can have one, and so can three bars without loose cells.
  This is the case k = 1 of the bounds 2k and 3k in the note.

Not proved here.

* The bounds 2k and 3k for holes of dimension k at least 2, and the bounds for commuting loops. The
  note proves them with homology and with groups.
* That the spaces of positions are homotopy equivalent. `Same` speaks about their parts and about
  loops, not about spheres of higher dimension.
* That the number of sliders is least. Moves of sliders are silent and are not counted.
* Anything about solid parts.
-/
namespace HoleFreeBars
open Tracks
open PairGates (Machine Slide put put_same put_other put_slide put_self)

variable {I J K X : Type}

/-! ## The table of a machine of bars -/

/-- Bars with the legal poses `P`. A step moves one bar by one and all other bars rest. A square
consists of steps of two different bars. -/
def poses (P : (J → Nat) → Prop) : Table (J → Nat) where
  ok := P
  step p q := ∃ i, Slide i p q
  square p q r s := ∃ i j, i ≠ j ∧ Slide i p q ∧ Slide j q r ∧ Slide j p s ∧ Slide i s r
  sym := fun ⟨i, h⟩ => ⟨i, h.back⟩
  irr := fun ⟨i, h⟩ => by have := h.one; omega
  sides := fun ⟨i, j, _, a, b, c, d⟩ => ⟨⟨i, a⟩, ⟨j, b⟩, ⟨j, c⟩, ⟨i, d⟩⟩

/-- The table of a machine of bars with pair rules. -/
def table (M : Machine J) : Table (J → Nat) := poses M.Legal

/-! ## One slider -/

section Slides

variable [DecidableEq J] {p q r s : J → Nat} {h i j : J} {a b : Nat}

theorem put_put (h : J) (a b : Nat) (p : J → Nat) : put h a (put h b p) = put h a p := by
  funext j
  by_cases e : j = h
  · rw [e, put_same, put_same]
  · rw [put_other e, put_other e, put_other e]

theorem put_eq (e : p h = a) : put h a p = p := by rw [← e, put_self]

/-- A step of another bar stays possible when the bar `h` is put somewhere. -/
theorem slide_put (a : Nat) (m : Slide i p q) (ne : i ≠ h) : Slide i (put h a p) (put h a q) where
  one := by rw [put_other ne, put_other ne]; exact m.one
  rest j nj := by
    by_cases e : j = h
    · rw [e, put_same, put_same]
    · rw [put_other e, put_other e]; exact m.rest j nj

theorem put_slide_self (a : Nat) (m : Slide h p q) : put h a p = put h a q := by
  funext j
  by_cases e : j = h
  · rw [e, put_same, put_same]
  · rw [put_other e, put_other e]; exact (m.rest j e).symm

/-- The step of one bar that lowers its position. -/
theorem lower (b : J) (p : J → Nat) (h : p b ≠ 0) : Slide b p (put b (p b - 1) p) := by
  have := put_slide (i := b) (a := p b) (b := p b - 1) (by omega) p
  rwa [put_self] at this

/-- In a square every other bar belongs to one of the two directions. -/
theorem square_sides {x y : J} (xy : x ≠ y) (ne : i ≠ j) (m1 : Slide i p q) (m2 : Slide j q r)
    (m3 : Slide j p s) (m4 : Slide i s r) :
    (p x = s x ∧ q x = r x ∧ p y = q y ∧ s y = r y) ∨
      (p x = q x ∧ s x = r x ∧ p y = s y ∧ q y = r y) := by
  by_cases e : x = i
  · subst e
    exact .inl ⟨(m3.rest _ ne).symm, (m2.rest _ ne).symm, (m1.rest _ (Ne.symm xy)).symm,
      (m4.rest _ (Ne.symm xy)).symm⟩
  · by_cases e' : y = j
    · subst e'
      exact .inl ⟨(m3.rest _ xy).symm, (m2.rest _ xy).symm, (m1.rest _ (Ne.symm ne)).symm,
        (m4.rest _ (Ne.symm ne)).symm⟩
    · exact .inr ⟨(m1.rest _ e).symm, (m4.rest _ e).symm, (m3.rest _ e').symm, (m2.rest _ e').symm⟩

end Slides

/-- The slider `h` can be added to the legal poses `Q` to give the legal poses `P`. In `Q` the
slider rests at 0 and the bars `x` and `y` are never in `U` and `V` at the same time. In `P` the
slider has two positions, and at 0 the bar `x` is not in `U`, at 1 the bar `y` is not in `V`. The
other conditions `S` do not look at the slider. -/
structure Adds [DecidableEq J] (P Q : (J → Nat) → Prop) (h x y : J) (U V : Nat → Prop)
    (S : (J → Nat) → Prop) : Prop where
  hx : x ≠ h
  hy : y ≠ h
  xy : x ≠ y
  blind : ∀ p a, S (put h a p) ↔ S p
  new : ∀ p, P p ↔ S p ∧ (p h = 0 ∧ ¬ U (p x) ∨ p h = 1 ∧ ¬ V (p y))
  old : ∀ p, Q p ↔ S p ∧ p h = 0 ∧ ¬ (U (p x) ∧ V (p y))

section One

variable [DecidableEq J] {P Q : (J → Nat) → Prop} {h x y : J} {U V : Nat → Prop}
  {S : (J → Nat) → Prop} {p q r s : J → Nat} {i j : J}

/-- The slider may be at `a` while the other bars are as in `p`. -/
def May (x y : J) (U V : Nat → Prop) (a : Nat) (p : J → Nat) : Prop :=
  a = 0 ∧ ¬ U (p x) ∨ a = 1 ∧ ¬ V (p y)

theorem Adds.put_legal (D : Adds P Q h x y U V S) (o : Q p) {a : Nat} (m : May x y U V a p) :
    P (put h a p) := by
  rw [D.new, D.blind, put_same, put_other D.hx, put_other D.hy]
  exact ⟨((D.old p).1 o).1, m⟩

theorem Adds.over (D : Adds P Q h x y U V S) (o : Q p) {a : Nat} (m : May x y U V a p) :
    Over (poses P) (fun p => put h 0 p) p (put h a p) :=
  ⟨D.put_legal o m, by show put h 0 (put h a p) = p; rw [put_put, put_eq ((D.old p).1 o).2.1]⟩

/-- A pose over `p` is `p` with a legal position of the slider. -/
theorem Adds.shape (D : Adds P Q h x y U V S)
    (o : Over (poses P) (fun p => put h 0 p) p q) : ∃ a, May x y U V a p ∧ q = put h a p := by
  obtain ⟨o, rfl⟩ := o
  refine ⟨q h, ?_, by rw [put_put, put_self]⟩
  have := ((D.new q).1 o).2
  show q h = 0 ∧ ¬ U (put h 0 q x) ∨ q h = 1 ∧ ¬ V (put h 0 q y)
  rw [put_other D.hx, put_other D.hy]; exact this

theorem Adds.moved (D : Adds P Q h x y U V S) (o : Q p) (o' : Q q) (m : Slide i p q) : i ≠ h := by
  rintro rfl
  have := m.one
  have := ((D.old p).1 o).2.1
  have := ((D.old q).1 o').2.1
  omega

open Classical in
/-- **One slider.** Forgetting the slider is a tight reading. -/
theorem Adds.tight (D : Adds P Q h x y U V S) : Tight (poses P) (poses Q) fun p => put h 0 p where
  fit {p} o := by
    have o := (D.new p).1 o
    refine (D.old _).2 ⟨(D.blind _ _).2 o.1, put_same _ _ _, ?_⟩
    rw [put_other D.hx, put_other D.hy]
    rintro ⟨u, v⟩
    rcases o.2 with k | k
    · exact k.2 u
    · exact k.2 v
  move _ _ := fun ⟨i, m⟩ => by
    by_cases e : i = h
    · subst e; exact .inl (put_slide_self 0 m).symm
    · exact .inr ⟨i, slide_put 0 m e⟩
  down _ _ _ _ := fun ⟨i, j, ne, m1, m2, m3, m4⟩ => by
    by_cases e : i = h
    · subst e; exact .inl ⟨(put_slide_self 0 m1).symm, put_slide_self 0 m4⟩
    · by_cases e' : j = h
      · subst e'; exact .inr (.inl ⟨(put_slide_self 0 m2).symm, (put_slide_self 0 m3).symm⟩)
      · exact .inr (.inr ⟨i, j, ne, slide_put 0 m1 e, slide_put 0 m2 e', slide_put 0 m3 e',
          slide_put 0 m4 e⟩)
  fiber p o := by
    have some : ∃ c, May x y U V c p := by
      by_cases u : U (p x)
      · exact ⟨1, .inr ⟨rfl, fun v => ((D.old p).1 o).2.2 ⟨u, v⟩⟩⟩
      · exact ⟨0, .inl ⟨rfl, u⟩⟩
    obtain ⟨c, hc⟩ := some
    have small : ∀ {a}, May x y U V a p → a ≤ 1 := by
      intro a m; rcases m with m | m <;> omega
    refine Simple.push (T := fun q => q = put h c p) (.point rfl fun _ h => h)
      (fun q e => e ▸ D.over o hc) (fun _ => put h c p) (fun _ _ => rfl) ?_ ?_
    · intro q hq
      obtain ⟨a, ha, rfl⟩ := D.shape hq
      have := small ha; have := small hc
      by_cases e : a = c
      · exact .inl (by rw [e])
      · exact .inr ⟨h, put_slide (by omega) p⟩
    · rintro q r hq hr ⟨i, m⟩
      obtain ⟨a, ha, rfl⟩ := D.shape hq
      obtain ⟨b, hb, rfl⟩ := D.shape hr
      have := small ha; have := small hb; have := small hc
      have ne : a ≠ b := by rintro rfl; have := m.one; omega
      refine .inl ⟨rfl, ?_⟩
      have : a = c ∨ b = c := by omega
      rcases this with e | e
      · exact .inl (by rw [e])
      · exact .inr (by rw [e])
  edge {p q} o o' := fun ⟨i, m⟩ => by
    have e := D.moved o o' m
    have common : ∃ c, May x y U V c p ∧ May x y U V c q := by
      have k := ((D.old p).1 o).2.2
      have k' := ((D.old q).1 o').2.2
      by_cases u : U (p x) ∨ U (q x)
      · by_cases v : V (p y) ∨ V (q y)
        · exfalso
          by_cases c : i = x
          · subst c
            have : q y = p y := m.rest y (Ne.symm D.xy)
            rw [this] at v k'
            have v : V (p y) := v.elim id id
            exact u.elim (fun u => k ⟨u, v⟩) fun u => k' ⟨u, v⟩
          · have : q x = p x := m.rest x (Ne.symm c)
            rw [this] at u k'
            have u : U (p x) := u.elim id id
            exact v.elim (fun v => k ⟨u, v⟩) fun v => k' ⟨u, v⟩
        · exact ⟨1, .inr ⟨rfl, fun w => v (.inl w)⟩, .inr ⟨rfl, fun w => v (.inr w)⟩⟩
      · exact ⟨0, .inl ⟨rfl, fun w => u (.inl w)⟩, .inl ⟨rfl, fun w => u (.inr w)⟩⟩
    obtain ⟨c, h1, h2⟩ := common
    exact ⟨_, _, D.over o h1, D.over o' h2, i, slide_put c m e⟩
  ladder {p p' q q' r r'} := fun ⟨i, m⟩ c d => by
    have o : Q p := by
      have := (D.new _).1 c.start.1
      refine (D.old p).2 ?_
      obtain ⟨a, ha, -⟩ := D.shape c.start
      have e0 : put h 0 q = p := c.start.2
      refine ⟨by rw [← e0, D.blind]; exact this.1, by rw [← e0, put_same], ?_⟩
      rintro ⟨u, v⟩
      rcases ha with k | k
      · exact k.2 u
      · exact k.2 v
    have o' : Q p' := by
      have := (D.new _).1 c.stop.1
      refine (D.old p').2 ?_
      obtain ⟨a, ha, -⟩ := D.shape c.stop
      have e0 : put h 0 q' = p' := c.stop.2
      refine ⟨by rw [← e0, D.blind]; exact this.1, by rw [← e0, put_same], ?_⟩
      rintro ⟨u, v⟩
      rcases ha with k | k
      · exact k.2 u
      · exact k.2 v
    have ih := D.moved o o' m
    have same : ∀ {a b : Nat}, (∃ k, Slide k (put h a p) (put h b p')) → a = b := by
      rintro a b ⟨k, n⟩
      by_cases e : k = h
      · subst e
        have := n.rest i ih
        rw [put_other ih, put_other ih] at this
        have := m.one
        omega
      · have := n.rest h (Ne.symm e)
        rw [put_same, put_same] at this
        exact this.symm
    obtain ⟨a, ha, rfl⟩ := D.shape c.start
    obtain ⟨a', ha', rfl⟩ := D.shape c.stop
    obtain ⟨b, hb, rfl⟩ := D.shape d.start
    obtain ⟨b', hb', rfl⟩ := D.shape d.stop
    obtain rfl := same c.step
    obtain rfl := same d.step
    by_cases e : a = b
    · subst e; exact .refl c
    · have near : b = a+1 ∨ a = b+1 := by
        rcases ha with k | k <;> rcases hb with l | l <;> omega
      refine ⟨[put h b p], [put h b p'], .move c.start ⟨h, put_slide near p⟩ (.stop d.start),
        .move c.stop ⟨h, put_slide near p'⟩ (.stop d.stop), ?_⟩
      exact (Deform.square (A := (poses P).on fun t => P t ∧ (put h 0 t = p ∨ put h 0 t = p')) []
        ⟨i, h, ih, slide_put a m ih, put_slide near p', put_slide near p, slide_put b m ih⟩
        ⟨c.stop.1, .inr c.stop.2⟩ ⟨d.stop.1, .inr d.stop.2⟩ ⟨d.start.1, .inl d.start.2⟩).symm
  up {p q r s} op oq or' os := fun ⟨i, j, ne, m1, m2, m3, m4⟩ => by
    have hi := D.moved op oq m1
    have hj := D.moved oq or' m2
    have common : ∃ c, May x y U V c p ∧ May x y U V c q ∧ May x y U V c r ∧ May x y U V c s := by
      have k1 := ((D.old p).1 op).2.2
      have k2 := ((D.old q).1 oq).2.2
      have k3 := ((D.old r).1 or').2.2
      have k4 := ((D.old s).1 os).2.2
      have key : (¬ U (p x) ∧ ¬ U (q x) ∧ ¬ U (r x) ∧ ¬ U (s x)) ∨
          (¬ V (p y) ∧ ¬ V (q y) ∧ ¬ V (r y) ∧ ¬ V (s y)) := by
        rcases square_sides D.xy ne m1 m2 m3 m4 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · rw [← e1, ← e2, ← e3, ← e4]
          rw [← e3] at k2; rw [← e2, ← e4] at k3; rw [← e1] at k4
          by_cases u1 : U (p x) <;> by_cases u2 : U (q x) <;> by_cases v1 : V (p y) <;>
            by_cases v2 : V (s y) <;> simp_all
        · rw [← e1, ← e2, ← e3, ← e4]
          rw [← e1] at k2; rw [← e2, ← e4] at k3; rw [← e3] at k4
          by_cases u1 : U (p x) <;> by_cases u2 : U (s x) <;> by_cases v1 : V (p y) <;>
            by_cases v2 : V (q y) <;> simp_all
      rcases key with ⟨u1, u2, u3, u4⟩ | ⟨v1, v2, v3, v4⟩
      · exact ⟨0, .inl ⟨rfl, u1⟩, .inl ⟨rfl, u2⟩, .inl ⟨rfl, u3⟩, .inl ⟨rfl, u4⟩⟩
      · exact ⟨1, .inr ⟨rfl, v1⟩, .inr ⟨rfl, v2⟩, .inr ⟨rfl, v3⟩, .inr ⟨rfl, v4⟩⟩
    obtain ⟨c, h1, h2, h3, h4⟩ := common
    exact ⟨_, _, _, _, D.over op h1, D.over oq h2, D.over or' h3, D.over os h4, i, j, ne,
      slide_put c m1 hi, slide_put c m2 hj, slide_put c m3 hj, slide_put c m4 hi⟩

end One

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

/-- **Any cover of the loose cells will do.** Take finitely many blocks that consist of loose cells and
contain all of them. With one slider for each block no board has a loose cell, and the new
machine plays the old one. So the least number of products of rows and columns inside the loose
cells that cover them is enough. -/
theorem cover_walls (M : Machine I) (B : K → Block I) (all : List K) (every : ∀ k, k ∈ all)
    (inside : ∀ k a b, a ≤ M.top (B k).x → b ≤ M.top (B k).y → (B k).rows a → (B k).cols b →
      Loose M (B k).x (B k).y a b)
    (cover : ∀ i j a b, i ≠ j → Loose M i j a b → ∃ k, (B k).Covers i j a b) :
    OnePiece (slide M B) ∧ Same (table (slide M B)) (table M) shown :=
  ⟨slide_onePiece inside cover,
    block_lemma M B all every fun k a b la lb r c => (inside k a b la lb r c).1.2.2⟩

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

/-! ## Every simple graph with three visible bars -/

/-- **Sliding down a rank.** Every pose of `S` except `t` can move by `f` to a pose of lower rank.
It has no other neighbour of lower rank, and two neighbours of equal rank form a square with their
images. Then `S` is simple. -/
theorem simple_of_rank {A : Table X} {S : X → Prop} {t : X} (rank : X → Nat) (f : X → X) (N : Nat)
    (bound : ∀ x, S x → rank x ≤ N) (ht : S t) (low : rank t = 0)
    (zero : ∀ x, S x → rank x = 0 → x = t)
    (down : ∀ x, S x → rank x ≠ 0 → S (f x) ∧ rank (f x) < rank x ∧ A.step x (f x))
    (one : ∀ x y, S x → S y → A.step x y → rank y < rank x → f x = y)
    (flat : ∀ x y, S x → S y → A.step x y → rank x = rank y → A.square x y (f y) (f x)) :
    Simple A S := by
  have all : ∀ k, Simple A fun x => S x ∧ rank x ≤ k := by
    intro k
    induction k with
    | zero => exact .point ⟨ht, by omega⟩ fun x h => zero x h.1 (by omega)
    | succ k ih =>
      refine Simple.push ih (fun x h => ⟨h.1, by omega⟩)
        (fun x => if rank x = k + 1 then f x else x) ?_ ?_ ?_
      · intro x h
        by_cases e : rank x = k + 1
        · have := down x h.1 (by omega)
          simp only [if_pos e]
          exact ⟨this.1, by omega⟩
        · simp only [if_neg e]
          exact ⟨h.1, by omega⟩
      · intro x h
        by_cases e : rank x = k + 1
        · simp only [if_pos e]
          exact .inr (down x h.1 (by omega)).2.2
        · simp only [if_neg e]
          exact .inl trivial
      · intro x y hx hy m
        by_cases e : rank x = k + 1 <;> by_cases e' : rank y = k + 1
        · simp only [if_pos e, if_pos e']
          exact .inr (.inr (flat x y hx.1 hy.1 m (by omega)))
        · have := one x y hx.1 hy.1 m (by omega)
          simp only [if_pos e, if_neg e']
          exact .inl ⟨this, .inr trivial⟩
        · have := one y x hy.1 hx.1 (A.sym m) (by omega)
          simp only [if_neg e, if_pos e']
          exact .inl ⟨this.symm, .inl trivial⟩
        · simp only [if_neg e, if_neg e']
          exact .inr (.inl ⟨trivial, trivial⟩)
  exact (all N).congr fun x => ⟨fun h => h.1, fun h => ⟨h, bound x h⟩⟩

/-- The three visible bars. -/
inductive Bar
  | x | y | z
deriving DecidableEq

/-- The card with `n` columns and `n` rows. At `x = 0` the peg is in a row: `z` is `3j` or `3j+1`
and `y` runs. At `x = 2` it is in a column: `y` is `3i` or `3i+1` and `z` runs. The position
`x = 1` needs `y = 3i+1` and `z = 3j+1`, and this cell of the board between `y` and `z` is open
only for a mark. -/
def card (n : Nat) (mark : Nat → Nat → Prop) : Machine Bar where
  top
    | .x => 2
    | .y => 3 * n - 2
    | .z => 3 * n - 2
  ok
    | .x, .y => fun a b => a = 0 ∨ b % 3 = 1 ∨ (a = 2 ∧ b % 3 = 0)
    | .x, .z => fun a b => a = 2 ∨ b % 3 = 1 ∨ (a = 0 ∧ b % 3 = 0)
    | .y, .z => fun a b => a % 3 = 1 → b % 3 = 1 → mark (a / 3) (b / 3)
    | _, _ => fun _ _ => True

section Card

variable {n : Nat} {mark : Nat → Nat → Prop} {p q r s : Bar → Nat} {b c : Bar}

/-- The legal poses of the card. -/
structure Good (n : Nat) (mark : Nat → Nat → Prop) (p : Bar → Nat) : Prop where
  low : p .x ≤ 2 ∧ p .y ≤ 3 * n - 2 ∧ p .z ≤ 3 * n - 2
  xy : p .x = 0 ∨ p .y % 3 = 1 ∨ (p .x = 2 ∧ p .y % 3 = 0)
  xz : p .x = 2 ∨ p .z % 3 = 1 ∨ (p .x = 0 ∧ p .z % 3 = 0)
  yz : p .y % 3 = 1 → p .z % 3 = 1 → mark (p .y / 3) (p .z / 3)

theorem card_legal : (card n mark).Legal p ↔ Good n mark p := by
  constructor
  · intro h
    exact ⟨⟨h.low .x, h.low .y, h.low .z⟩, h.fit .x .y (by decide), h.fit .x .z (by decide),
      h.fit .y .z (by decide)⟩
  · intro h
    constructor
    · rintro (_ | _ | _)
      · exact h.low.1
      · exact h.low.2.1
      · exact h.low.2.2
    · rintro (_ | _ | _) (_ | _ | _) ne
      · exact absurd rfl ne
      · exact h.xy
      · exact h.xz
      · trivial
      · exact absurd rfl ne
      · exact h.yz
      · trivial
      · trivial
      · exact absurd rfl ne

/-- Rows are `(false, j)` and columns are `(true, i)`. They are joined at the marks. -/
def grid (n : Nat) (mark : Nat → Nat → Prop) : Table (Bool × Nat) where
  ok v := v.2 < n
  step u v := (u.1 = false ∧ v.1 = true ∧ mark v.2 u.2) ∨ (u.1 = true ∧ v.1 = false ∧ mark u.2 v.2)
  square _ _ _ _ := False
  sym h := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inr ⟨h2, h1, h3⟩
    · exact .inl ⟨h2, h1, h3⟩
  irr h := by
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h1] at h2; exact Bool.noConfusion h2
    · rw [h1] at h2; exact Bool.noConfusion h2
  sides h := h.elim

/-- The row or column of a pose. The middle position `x = 1` counts to its row. -/
def place (p : Bar → Nat) : Bool × Nat := if p .x = 2 then (true, p .y / 3) else (false, p .z / 3)

theorem place_column (h : p .x = 2) : place p = (true, p .y / 3) := if_pos h

theorem place_row (h : p .x ≠ 2) : place p = (false, p .z / 3) := if_neg h

/-- A pose is known by its three positions. -/
theorem bar_ext (h1 : p .x = q .x) (h2 : p .y = q .y) (h3 : p .z = q .z) : p = q := by
  funext b; cases b <;> assumption

/-- What a step does to the three positions. -/
theorem slide_cases (m : Slide b p q) :
    (b = .x ∧ (q .x = p .x + 1 ∨ p .x = q .x + 1) ∧ q .y = p .y ∧ q .z = p .z) ∨
    (b = .y ∧ q .x = p .x ∧ (q .y = p .y + 1 ∨ p .y = q .y + 1) ∧ q .z = p .z) ∨
    (b = .z ∧ q .x = p .x ∧ q .y = p .y ∧ (q .z = p .z + 1 ∨ p .z = q .z + 1)) := by
  cases b with
  | x => exact .inl ⟨rfl, m.one, m.rest .y (by decide), m.rest .z (by decide)⟩
  | y => exact .inr (.inl ⟨rfl, m.rest .x (by decide), m.one, m.rest .z (by decide)⟩)
  | z => exact .inr (.inr ⟨rfl, m.rest .x (by decide), m.rest .y (by decide), m.one⟩)

/-- In a column the remainder of `y` is 0 or 1. -/
theorem Good.column (h : Good n mark p) (c : p .x = 2) : p .y % 3 ≠ 2 := by
  have := h.xy; omega

/-- In a row the remainder of `z` is 0 or 1. -/
theorem Good.row (h : Good n mark p) (c : p .x ≠ 2) : p .z % 3 ≠ 2 := by
  have := h.xz; omega

/-- The middle position of `x` needs the two cells of a mark. -/
theorem Good.middle (h : Good n mark p) (c : p .x = 1) : p .y % 3 = 1 ∧ p .z % 3 = 1 := by
  have h1 := h.xy; have h2 := h.xz
  constructor
  · omega
  · omega

/-- A step of `y` or `z` stays in its row or column. -/
theorem stay (hp : Good n mark p) (hq : Good n mark q) (m : Slide b p q) (ne : b ≠ .x) :
    place q = place p := by
  rcases slide_cases m with ⟨e, _⟩ | ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩
  · exact absurd e ne
  · by_cases c : p .x = 2
    · have h1 := hp.column c
      have h2 := hq.column (e1.trans c)
      rw [place_column c, place_column (e1.trans c)]
      have : q .y / 3 = p .y / 3 := by omega
      rw [this]
    · rw [place_row c, place_row (by rw [e1]; exact c), e3]
  · by_cases c : p .x = 2
    · rw [place_column c, place_column (e1.trans c), e2]
    · have c' : q .x ≠ 2 := by rw [e1]; exact c
      have h1 := hp.row c
      have h2 := hq.row c'
      rw [place_row c, place_row c']
      have : q .z / 3 = p .z / 3 := by omega
      rw [this]

/-- At `x = 1` no other bar can move. -/
theorem alone (hp : Good n mark p) (hq : Good n mark q) (m : Slide b p q) (ne : b ≠ .x)
    (c : p .x = 1) : False := by
  obtain ⟨h1, h2⟩ := hp.middle c
  rcases slide_cases m with ⟨e, _⟩ | ⟨-, e1, _, _⟩ | ⟨-, e1, _, _⟩
  · exact ne e
  · have := (hq.middle (e1.trans c)).1; omega
  · have := (hq.middle (e1.trans c)).2; omega

/-- No legal square contains a step of `x`. -/
theorem no_x (hp : Good n mark p) (hq : Good n mark q) (hr : Good n mark r) (hs : Good n mark s)
    (m1 : Slide .x p q) (ne : c ≠ .x) (m2 : Slide c q r) (m3 : Slide c p s) : False := by
  have l1 := hp.low.1; have l2 := hq.low.1; have o : q .x = p .x + 1 ∨ p .x = q .x + 1 := m1.one
  have : p .x = 1 ∨ q .x = 1 := by omega
  rcases this with h | h
  · exact alone hp hs m3 ne h
  · exact alone hq hr m2 ne h

/-- A step between a row and a column is the step of `x` at a mark. -/
theorem crossing_at (hp : Good n mark p) (hq : Good n mark q) (m : Slide b p q)
    (ne : place q ≠ place p) : ((p .x = 1 ∧ q .x = 2) ∨ (p .x = 2 ∧ q .x = 1)) ∧ q .y = p .y ∧
      q .z = p .z ∧ p .y % 3 = 1 ∧ p .z % 3 = 1 ∧ mark (p .y / 3) (p .z / 3) := by
  have l1 := hp.low.1; have l2 := hq.low.1
  rcases slide_cases m with ⟨-, a1, a2, a3⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · have x2 : p .x = 2 ∨ q .x = 2 := by
      refine Classical.byContradiction fun no => ne ?_
      rw [place_row fun z => no (.inl z), place_row fun z => no (.inr z), a3]
    have both : (p .x = 1 ∧ q .x = 2) ∨ (p .x = 2 ∧ q .x = 1) := by omega
    have yz : p .y % 3 = 1 ∧ p .z % 3 = 1 := by
      rcases both with ⟨h, _⟩ | ⟨_, h⟩
      · exact hp.middle h
      · rw [← a2, ← a3]; exact hq.middle h
    exact ⟨both, a2, a3, yz.1, yz.2, hp.yz yz.1 yz.2⟩
  · exact absurd (stay hp hq m (by rw [e]; decide)) ne
  · exact absurd (stay hp hq m (by rw [e]; decide)) ne

/-- The pose with the given positions. -/
def at3 (a b c : Nat) : Bar → Nat
  | .x => a
  | .y => b
  | .z => c

theorem slide_x {a a' b c : Nat} (h : a' = a + 1 ∨ a = a' + 1) :
    Slide .x (at3 a b c) (at3 a' b c) :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

/-- Both ends of a mark. -/
theorem mark_ends {i j : Nat} (hi : i < n) (hj : j < n) (k : mark i j) {a : Nat} (h : a ≤ 2) :
    Good n mark (at3 a (3 * i + 1) (3 * j + 1)) := by
  refine ⟨⟨h, ?_, ?_⟩, .inr (.inl ?_), .inr (.inl ?_), fun _ _ => ?_⟩
  · show 3 * i + 1 ≤ 3 * n - 2; omega
  · show 3 * j + 1 ≤ 3 * n - 2; omega
  · show (3 * i + 1) % 3 = 1; omega
  · show (3 * j + 1) % 3 = 1; omega
  · show mark ((3 * i + 1) / 3) ((3 * j + 1) / 3)
    rw [show (3 * i + 1) / 3 = i by omega, show (3 * j + 1) / 3 = j by omega]
    exact k

set_option linter.unusedVariables false in
/-- The poses of a row can be pushed to its left end: first back from `x = 1`, then down to the
line `z = 3j`, then along this line. -/
theorem row_simple {j : Nat} (hj : j < n) :
    Simple (table (card n mark)) (Over (table (card n mark)) place (false, j)) := by
  have read : ∀ {p}, Over (table (card n mark)) place (false, j) p →
      Good n mark p ∧ p .x ≠ 2 ∧ p .z / 3 = j := by
    rintro p ⟨o, e⟩
    have g := card_legal.1 o
    by_cases c : p .x = 2
    · rw [place_column c] at e; exact Bool.noConfusion (congrArg Prod.fst e)
    · rw [place_row c] at e; exact ⟨g, c, congrArg Prod.snd e⟩
  have back : ∀ {p}, Good n mark p → p .x ≠ 2 → p .z / 3 = j →
      Over (table (card n mark)) place (false, j) p := fun {p} g c e =>
    ⟨card_legal.2 g, by rw [place_row c, e]⟩
  let rank : (Bar → Nat) → Nat := fun p =>
    if p .x = 1 then 3 * n + 2 else if p .z % 3 = 1 then 3 * n + 1 else p .y
  let f : (Bar → Nat) → Bar → Nat := fun p =>
    if p .x = 1 then put .x (p .x - 1) p else if p .z % 3 = 1 then put .z (p .z - 1) p
    else put .y (p .y - 1) p
  have r1 : ∀ {p}, p .x = 1 → rank p = 3 * n + 2 ∧ f p = put .x (p .x - 1) p := fun h =>
    ⟨if_pos h, if_pos h⟩
  have r2 : ∀ {p}, p .x ≠ 1 → p .z % 3 = 1 → rank p = 3 * n + 1 ∧ f p = put .z (p .z - 1) p :=
    fun h h' => ⟨(if_neg h).trans (if_pos h'), (if_neg h).trans (if_pos h')⟩
  have r3 : ∀ {p}, p .x ≠ 1 → p .z % 3 ≠ 1 → rank p = p .y ∧ f p = put .y (p .y - 1) p :=
    fun h h' => ⟨(if_neg h).trans (if_neg h'), (if_neg h).trans (if_neg h')⟩
  refine simple_of_rank (t := at3 0 0 (3 * j)) rank f (3 * n + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p o
    have g := (read o).1.low
    by_cases h : p .x = 1
    · rw [(r1 h).1]; exact Nat.le_refl _
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1]; omega
      · rw [(r3 h h').1]; omega
  · refine back ⟨⟨by show 0 ≤ 2; omega, by show 0 ≤ 3 * n - 2; omega,
      by show 3 * j ≤ 3 * n - 2; omega⟩, .inl rfl, .inr (.inr ⟨rfl, by show 3 * j % 3 = 0; omega⟩),
      fun h _ => absurd h (by show ¬ 0 % 3 = 1; decide)⟩ (by show ¬ (0 : Nat) = 2; decide)
      (by show 3 * j / 3 = j; omega)
  · exact (r3 (p := at3 0 0 (3 * j)) (by show ¬ (0 : Nat) = 1; decide)
      (by show ¬ 3 * j % 3 = 1; omega)).1
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have l := g.low.1
    have w := g.row c
    by_cases h : p .x = 1
    · rw [(r1 h).1] at e; omega
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1] at e; omega
      · rw [(r3 h h').1] at e
        exact bar_ext (by show p .x = 0; omega) e (by show p .z = 3 * j; omega)
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have l := g.low
    have w := g.row c
    by_cases h : p .x = 1
    · obtain ⟨y1, z1⟩ := g.middle h
      have m := lower .x p (by omega)
      obtain ⟨-, a1, a2, a3⟩ | ⟨e, _⟩ | ⟨e, _⟩ := slide_cases m
      · rw [(r1 h).1, (r1 h).2]
        have x0 : put .x (p .x - 1) p .x = 0 := by rw [put_same]; omega
        have o' := back (p := put .x (p .x - 1) p)
          ⟨by rw [a2, a3, x0]; omega, .inl x0, .inr (.inl (by rw [a3]; exact z1)),
            by rw [a2, a3]; exact g.yz⟩ (by omega) (by rw [a3]; exact z)
        refine ⟨o', ?_, _, m⟩
        rw [(r2 (by omega) (by rw [a3]; exact z1)).1]; omega
      · cases e
      · cases e
    · by_cases h' : p .z % 3 = 1
      · have m := lower .z p (by omega)
        obtain ⟨e, _⟩ | ⟨e, _⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · cases e
        · cases e
        · rw [(r2 h h').1, (r2 h h').2]
          have z0 : put .z (p .z - 1) p .z = p .z - 1 := put_same _ _ _
          have o' := back (p := put .z (p .z - 1) p)
            ⟨by rw [a1, a2, z0]; omega, .inl (by omega), .inr (.inr ⟨by omega, by omega⟩),
              fun _ k => by omega⟩ (by omega) (by omega)
          refine ⟨o', ?_, _, m⟩
          rw [(r3 (by omega) (by omega)).1, a2]; omega
      · rw [(r3 h h').1] at e
        have m := lower .y p e
        obtain ⟨e, _⟩ | ⟨-, a1, a2, a3⟩ | ⟨e, _⟩ := slide_cases m
        · cases e
        · rw [(r3 h h').1, (r3 h h').2]
          have y0 : put .y (p .y - 1) p .y = p .y - 1 := put_same _ _ _
          have o' := back (p := put .y (p .y - 1) p)
            ⟨by rw [a1, a3, y0]; omega, .inl (by omega), .inr (.inr ⟨by omega, by omega⟩),
              fun _ k => by omega⟩ (by omega) (by omega)
          refine ⟨o', ?_, _, m⟩
          rw [(r3 (by omega) (by omega)).1, y0]; omega
        · cases e
  · rintro p q o o' ⟨b, m⟩ lt
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.row c; have w' := g'.row c'
    by_cases h : p .x = 1
    · by_cases hb : b = .x
      · subst hb
        rw [(r1 h).2]
        have : q .x = 0 := by have := m.one; omega
        exact bar_ext (by rw [put_same]; omega) (by rw [put_other (by decide)]; exact (m.rest .y (by decide)).symm)
          (by rw [put_other (by decide)]; exact (m.rest .z (by decide)).symm)
      · exact (alone g g' m hb h).elim
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1] at lt
        rw [(r2 h h').2]
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
        have q2 : q .z % 3 ≠ 1 := fun k => by rw [(r2 q1 k).1] at lt; omega
        obtain ⟨-, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ := slide_cases m
        · omega
        · omega
        · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm)
            (by rw [put_other (by decide)]; exact a2.symm) (by rw [put_same]; omega)
      · rw [(r3 h h').1] at lt
        rw [(r3 h h').2]
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
        have q2 : q .z % 3 ≠ 1 := fun k => by rw [(r2 q1 k).1] at lt; omega
        rw [(r3 q1 q2).1] at lt
        obtain ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · omega
        · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm) (by rw [put_same]; omega)
            (by rw [put_other (by decide)]; exact a3.symm)
        · omega
  · rintro p q o o' ⟨b, m⟩ eq
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.row c; have w' := g'.row c'
    by_cases h : p .x = 1
    · rw [(r1 h).1] at eq
      have q1 : q .x = 1 := Classical.byContradiction fun k => by
        by_cases k' : q .z % 3 = 1
        · rw [(r2 k k').1] at eq; omega
        · rw [(r3 k k').1] at eq; omega
      by_cases hb : b = .x
      · subst hb; have := m.one; omega
      · exact (alone g g' m hb h).elim
    · by_cases h' : p .z % 3 = 1
      · rw [(r2 h h').1] at eq
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at eq; omega
        have q2 : q .z % 3 = 1 := Classical.byContradiction fun k => by
          rw [(r3 q1 k).1] at eq; omega
        rw [(r2 h h').2, (r2 q1 q2).2]
        obtain ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · omega
        · refine ⟨.y, .z, by decide, m, lower .z q (by omega), lower .z p (by omega), ?_⟩
          rw [a3]
          exact slide_put _ m (by decide)
        · omega
      · rw [(r3 h h').1] at eq
        have q1 : q .x ≠ 1 := fun k => by rw [(r1 k).1] at eq; omega
        have q2 : q .z % 3 ≠ 1 := fun k => by rw [(r2 q1 k).1] at eq; omega
        rw [(r3 q1 q2).1] at eq
        obtain ⟨-, a1, a2, a3⟩ | ⟨rfl, a1, a2, a3⟩ | ⟨-, a1, a2, a3⟩ := slide_cases m
        · omega
        · omega
        · omega

set_option linter.unusedVariables false in
/-- The poses of a column can be pushed to its upper end: first to the line `y = 3i`, then along
this line. -/
theorem column_simple {i : Nat} (hi : i < n) :
    Simple (table (card n mark)) (Over (table (card n mark)) place (true, i)) := by
  have read : ∀ {p}, Over (table (card n mark)) place (true, i) p →
      Good n mark p ∧ p .x = 2 ∧ p .y / 3 = i := by
    rintro p ⟨o, e⟩
    have g := card_legal.1 o
    by_cases c : p .x = 2
    · rw [place_column c] at e; exact ⟨g, c, congrArg Prod.snd e⟩
    · rw [place_row c] at e; exact Bool.noConfusion (congrArg Prod.fst e)
  have back : ∀ {p}, Good n mark p → p .x = 2 → p .y / 3 = i →
      Over (table (card n mark)) place (true, i) p := fun {p} g c e =>
    ⟨card_legal.2 g, by rw [place_column c, e]⟩
  let rank : (Bar → Nat) → Nat := fun p => if p .y % 3 = 1 then 3 * n + 1 else p .z
  let f : (Bar → Nat) → Bar → Nat := fun p =>
    if p .y % 3 = 1 then put .y (p .y - 1) p else put .z (p .z - 1) p
  have r1 : ∀ {p}, p .y % 3 = 1 → rank p = 3 * n + 1 ∧ f p = put .y (p .y - 1) p := fun h =>
    ⟨if_pos h, if_pos h⟩
  have r2 : ∀ {p}, p .y % 3 ≠ 1 → rank p = p .z ∧ f p = put .z (p .z - 1) p := fun h =>
    ⟨if_neg h, if_neg h⟩
  refine simple_of_rank (t := at3 2 (3 * i) 0) rank f (3 * n + 1) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p o
    have g := (read o).1.low
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1]; exact Nat.le_refl _
    · rw [(r2 h).1]; omega
  · refine back ⟨⟨by show 2 ≤ 2; omega, by show 3 * i ≤ 3 * n - 2; omega,
      by show 0 ≤ 3 * n - 2; omega⟩, .inr (.inr ⟨rfl, by show 3 * i % 3 = 0; omega⟩), .inl rfl,
      fun h _ => absurd h (by show ¬ 3 * i % 3 = 1; omega)⟩ rfl (by show 3 * i / 3 = i; omega)
  · exact (r2 (p := at3 2 (3 * i) 0) (by show ¬ 3 * i % 3 = 1; omega)).1
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have w := g.column c
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1] at e; omega
    · rw [(r2 h).1] at e
      exact bar_ext c (by show p .y = 3 * i; omega) e
  · intro p o e
    obtain ⟨g, c, z⟩ := read o
    have l := g.low
    have w := g.column c
    by_cases h : p .y % 3 = 1
    · have m := lower .y p (by omega)
      obtain ⟨e, _⟩ | ⟨-, a1, _, a3⟩ | ⟨e, _⟩ := slide_cases m
      · cases e
      · rw [(r1 h).1, (r1 h).2]
        have y0 : put .y (p .y - 1) p .y = p .y - 1 := put_same _ _ _
        have o' := back (p := put .y (p .y - 1) p)
          ⟨by rw [a1, a3, y0]; omega, .inr (.inr ⟨by omega, by omega⟩), .inl (by omega),
            fun k _ => by omega⟩ (by omega) (by omega)
        refine ⟨o', ?_, _, m⟩
        rw [(r2 (by omega)).1, a3]; omega
      · cases e
    · rw [(r2 h).1] at e
      have m := lower .z p e
      obtain ⟨e, _⟩ | ⟨e, _⟩ | ⟨-, a1, a2, _⟩ := slide_cases m
      · cases e
      · cases e
      · rw [(r2 h).1, (r2 h).2]
        have z0 : put .z (p .z - 1) p .z = p .z - 1 := put_same _ _ _
        have o' := back (p := put .z (p .z - 1) p)
          ⟨by rw [a1, a2, z0]; omega, .inr (.inr ⟨by omega, by omega⟩), .inl (by omega),
            fun k _ => by omega⟩ (by omega) (by omega)
        refine ⟨o', ?_, _, m⟩
        rw [(r2 (by omega)).1, z0]; omega
  · rintro p q o o' ⟨b, m⟩ lt
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.column c; have w' := g'.column c'
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1] at lt
      rw [(r1 h).2]
      have q2 : q .y % 3 ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
      obtain ⟨-, a, _, _⟩ | ⟨rfl, a1, _, a3⟩ | ⟨-, _, a, _⟩ := slide_cases m
      · omega
      · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm) (by rw [put_same]; omega)
          (by rw [put_other (by decide)]; exact a3.symm)
      · omega
    · rw [(r2 h).1] at lt
      rw [(r2 h).2]
      have q2 : q .y % 3 ≠ 1 := fun k => by rw [(r1 k).1] at lt; omega
      rw [(r2 q2).1] at lt
      obtain ⟨-, a, _, _⟩ | ⟨-, _, a, _⟩ | ⟨rfl, a1, a2, _⟩ := slide_cases m
      · omega
      · omega
      · exact bar_ext (by rw [put_other (by decide)]; exact a1.symm)
          (by rw [put_other (by decide)]; exact a2.symm) (by rw [put_same]; omega)
  · rintro p q o o' ⟨b, m⟩ eq
    obtain ⟨g, c, z⟩ := read o
    obtain ⟨g', c', z'⟩ := read o'
    have l := g.low; have l' := g'.low
    have w := g.column c; have w' := g'.column c'
    by_cases h : p .y % 3 = 1
    · rw [(r1 h).1] at eq
      have q2 : q .y % 3 = 1 := Classical.byContradiction fun k => by
        rw [(r2 k).1] at eq; omega
      rw [(r1 h).2, (r1 q2).2]
      obtain ⟨-, a, _, _⟩ | ⟨-, _, a, _⟩ | ⟨rfl, _, a2, _⟩ := slide_cases m
      · omega
      · omega
      · refine ⟨.z, .y, by decide, m, lower .y q (by omega), lower .y p (by omega), ?_⟩
        rw [a2]
        exact slide_put _ m (by decide)
    · rw [(r2 h).1] at eq
      have q2 : q .y % 3 ≠ 1 := fun k => by rw [(r1 k).1] at eq; omega
      rw [(r2 q2).1] at eq
      obtain ⟨-, a, _, _⟩ | ⟨-, _, a, _⟩ | ⟨-, _, _, a⟩ := slide_cases m
      · omega
      · omega
      · omega

set_option linter.unusedVariables false in
/-- **The card reads as its rows and columns.** -/
theorem card_tight (pos : 0 < n) : Tight (table (card n mark)) (grid n mark) place where
  fit {p} o := by
    have g := (card_legal.1 o).low
    by_cases c : p .x = 2
    · rw [place_column c]; show p .y / 3 < n; omega
    · rw [place_row c]; show p .z / 3 < n; omega
  move {p q} o o' := fun ⟨b, m⟩ => by
    have g := card_legal.1 o
    have g' := card_legal.1 o'
    by_cases e : place q = place p
    · exact .inl e
    · obtain ⟨h, h1, h2, _, _, k⟩ := crossing_at g g' m e
      rcases h with ⟨a, a'⟩ | ⟨a, a'⟩
      · rw [place_row (p := p) (by omega), place_column a', h1]
        exact .inr (.inl ⟨rfl, rfl, k⟩)
      · rw [place_column a, place_row (p := q) (by omega), h2]
        exact .inr (.inr ⟨rfl, rfl, k⟩)
  down {p q r s} o1 o2 o3 o4 := fun ⟨b, c, ne, m1, m2, m3, m4⟩ => by
    have g1 := card_legal.1 o1; have g2 := card_legal.1 o2
    have g3 := card_legal.1 o3; have g4 := card_legal.1 o4
    have hb : b ≠ .x := by
      rintro rfl; exact no_x g1 g2 g3 g4 m1 (Ne.symm ne) m2 m3
    exact .inl ⟨stay g1 g2 m1 hb, (stay g4 g3 m4 hb).symm⟩
  fiber := fun (b, v) o => by
    cases b with
    | false => exact row_simple o
    | true => exact column_simple o
  edge := fun {u v} ou ov h => by
    obtain ⟨b, i⟩ := u
    obtain ⟨c, j⟩ := v
    have ou : i < n := ou
    have ov : j < n := ov
    have col : ∀ {i j : Nat}, place (at3 2 (3 * i + 1) (3 * j + 1)) = (true, i) := fun {i j} => by
      rw [place_column rfl]; show (true, (3 * i + 1) / 3) = _; rw [show (3 * i + 1) / 3 = i by omega]
    have row : ∀ {i j : Nat}, place (at3 1 (3 * i + 1) (3 * j + 1)) = (false, j) := fun {i j} => by
      rw [place_row (by show ¬ (1 : Nat) = 2; decide)]
      show (false, (3 * j + 1) / 3) = _; rw [show (3 * j + 1) / 3 = j by omega]
    rcases h with ⟨h1, h2, k⟩ | ⟨h1, h2, k⟩
    · obtain rfl : b = false := h1
      obtain rfl : c = true := h2
      exact ⟨_, _, ⟨card_legal.2 (mark_ends ov ou k (by omega)), row⟩,
        ⟨card_legal.2 (mark_ends ov ou k (by omega)), col⟩, .x, slide_x (.inl rfl)⟩
    · obtain rfl : b = true := h1
      obtain rfl : c = false := h2
      exact ⟨_, _, ⟨card_legal.2 (mark_ends ou ov k (by omega)), col⟩,
        ⟨card_legal.2 (mark_ends ou ov k (by omega)), row⟩, .x, slide_x (.inr rfl)⟩
  ladder := fun {u v p p' q q'} h c d => by
    have ne : ∀ {p p'}, Cross (table (card n mark)) place u v p p' → place p' ≠ place p := by
      intro p p' c e
      rw [c.start.2, c.stop.2] at e
      exact (grid n mark).irr (e ▸ h)
    obtain ⟨b, m⟩ := c.step
    obtain ⟨b', m'⟩ := d.step
    obtain ⟨h0, h1, h2, h3, h4, _⟩ :=
      crossing_at (card_legal.1 c.start.1) (card_legal.1 c.stop.1) m (ne c)
    obtain ⟨k0, k1, k2, k3, k4, _⟩ :=
      crossing_at (card_legal.1 d.start.1) (card_legal.1 d.stop.1) m' (ne d)
    have e1 := c.start.2.trans d.start.2.symm
    have e2 := c.stop.2.trans d.stop.2.symm
    have same : p = q ∧ p' = q' := by
      rcases h0 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases k0 with ⟨l, l'⟩ | ⟨l, l'⟩
      · rw [place_row (p := p) (by omega), place_row (p := q) (by omega)] at e1
        rw [place_column a', place_column l'] at e2
        have e1 := congrArg Prod.snd e1
        have e2 := congrArg Prod.snd e2
        simp only at e1 e2
        exact ⟨bar_ext (by omega) (by omega) (by omega), bar_ext (by omega) (by omega) (by omega)⟩
      · rw [place_row (p := p) (by omega), place_column l] at e1
        exact Bool.noConfusion (congrArg Prod.fst e1)
      · rw [place_column a, place_row (p := q) (by omega)] at e1
        exact Bool.noConfusion (congrArg Prod.fst e1)
      · rw [place_column a, place_column l] at e1
        rw [place_row (p := p') (by omega), place_row (p := q') (by omega)] at e2
        have e1 := congrArg Prod.snd e1
        have e2 := congrArg Prod.snd e2
        simp only at e1 e2
        exact ⟨bar_ext (by omega) (by omega) (by omega), bar_ext (by omega) (by omega) (by omega)⟩
    obtain ⟨rfl, rfl⟩ := same
    exact .refl c
  up _ _ _ _ h := h.elim

end Card

/-! ### Rows and columns make vertices -/

/-- The simple graph on the vertices `0, ..., n-1` with the edges `adj`, as a table: a move goes
along an edge and there are no squares. -/
def graph (n : Nat) (adj : Nat → Nat → Prop) (sym : ∀ {u v}, adj u v → adj v u)
    (irr : ∀ {v}, ¬ adj v v) : Table Nat where
  ok v := v < n
  step := adj
  square _ _ _ _ := False
  sym := sym
  irr := irr
  sides h := h.elim

/-- The marks of a graph. Row `v` and column `v` always meet. Column `u` and row `v` with `u < v`
meet when `u` and `v` are joined. -/
def marks (adj : Nat → Nat → Prop) (i j : Nat) : Prop := i = j ∨ (i < j ∧ adj i j)

section Merge

variable {n : Nat} {adj : Nat → Nat → Prop} {sym : ∀ {u v}, adj u v → adj v u}
  {irr : ∀ {v}, ¬ adj v v}

/-- Row `v` and column `v` together are the vertex `v`. -/
theorem merge_tight : Tight (grid n (marks adj)) (graph n adj sym irr) Prod.snd where
  fit o := o
  move _ _ h := by
    rcases h with ⟨_, _, h | h⟩ | ⟨_, _, h | h⟩
    · exact .inl h
    · exact .inr (sym h.2)
    · exact .inl h.symm
    · exact .inr h.2
  down _ _ _ _ h := h.elim
  fiber := fun v o => by
    refine Simple.push (T := fun u => u = (false, v)) (.point rfl fun _ h => h)
      (fun u e => e ▸ ⟨o, rfl⟩) (fun _ => (false, v)) (fun _ _ => rfl) ?_ ?_
    · rintro ⟨b, w⟩ ⟨_, e⟩
      obtain rfl : w = v := e
      cases b with
      | false => exact .inl rfl
      | true => exact .inr (.inr ⟨rfl, rfl, .inl rfl⟩)
    · rintro ⟨b, w⟩ ⟨c, w'⟩ ⟨_, e⟩ ⟨_, e'⟩ m
      obtain rfl : w = v := e
      obtain rfl : w' = w := e'
      refine .inl ⟨rfl, ?_⟩
      rcases m with ⟨h, _⟩ | ⟨_, h, _⟩
      · obtain rfl : b = false := h
        exact .inl rfl
      · obtain rfl : c = false := h
        exact .inr rfl
  edge := fun {u v} ou ov m => by
    have m : adj u v := m
    have ne : u ≠ v := fun e => irr (e ▸ m)
    by_cases lt : u < v
    · exact ⟨(true, u), (false, v), ⟨ou, rfl⟩, ⟨ov, rfl⟩, .inr ⟨rfl, rfl, .inr ⟨lt, m⟩⟩⟩
    · exact ⟨(false, u), (true, v), ⟨ou, rfl⟩, ⟨ov, rfl⟩,
        .inl ⟨rfl, rfl, .inr ⟨by show v < u; omega, sym m⟩⟩⟩
  ladder := fun {u v p p' q q'} m c d => by
    have m : adj u v := m
    have ne : u ≠ v := fun e => irr (e ▸ m)
    have shape : ∀ {p p'}, Cross (grid n (marks adj)) Prod.snd u v p p' →
        (u < v ∧ p = (true, u) ∧ p' = (false, v)) ∨ (v < u ∧ p = (false, u) ∧ p' = (true, v)) := by
      rintro ⟨b, w⟩ ⟨b', w'⟩ ⟨⟨_, e⟩, ⟨_, e'⟩, s⟩
      obtain rfl : w = u := e
      obtain rfl : w' = v := e'
      rcases s with ⟨h1, h2, h | h⟩ | ⟨h1, h2, h | h⟩
      · exact absurd (show w' = w from h).symm ne
      · obtain rfl : b = false := h1
        obtain rfl : b' = true := h2
        exact .inr ⟨h.1, rfl, rfl⟩
      · exact absurd (show w = w' from h) ne
      · obtain rfl : b = true := h1
        obtain rfl : b' = false := h2
        exact .inl ⟨h.1, rfl, rfl⟩
    have same : p = q ∧ p' = q' := by
      rcases shape c with ⟨l, h1, h2⟩ | ⟨l, h1, h2⟩ <;> rcases shape d with ⟨l', k1, k2⟩ | ⟨l', k1, k2⟩
      · exact ⟨h1.trans k1.symm, h2.trans k2.symm⟩
      · omega
      · omega
      · exact ⟨h1.trans k1.symm, h2.trans k2.symm⟩
    obtain ⟨rfl, rfl⟩ := same
    exact .refl c
  up _ _ _ _ h := h.elim

end Merge

/-! ### The graph theorem -/

section Graphs

variable {n : Nat} {adj : Nat → Nat → Prop}

/-- The loose cells of column `s`: all cells without a mark, except in the last column and the last
row, which lie on the rim. -/
def islands (n : Nat) (adj : Nat → Nat → Prop) (s : Fin (n - 1)) : Block Bar where
  x := .y
  y := .z
  ne := by decide
  rows a := a = 3 * s.val + 1
  cols b := b % 3 = 1 ∧ b / 3 < n - 1 ∧ ¬ marks adj s.val (b / 3)

/-- The machine of a graph: three visible bars and a slider for every vertex except the last. -/
def machine (n : Nat) (adj : Nat → Nat → Prop) : Machine (Bar ⊕ Fin (n - 1)) :=
  slide (card n (marks adj)) (islands n adj)

/-- The vertex that a pose shows: the column at `x = 2` and the row otherwise. -/
def vertex (p : Bar ⊕ Fin (n - 1) → Nat) : Nat :=
  if p (.inl .x) = 2 then p (.inl .y) / 3 else p (.inl .z) / 3

theorem vertex_eq : (vertex : (Bar ⊕ Fin (n - 1) → Nat) → Nat) = fun p => (place (shown p)).2 := by
  funext p
  unfold vertex place shown
  by_cases h : p (.inl .x) = 2
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem machine_same (pos : 0 < n) (sym : ∀ {u v}, adj u v → adj v u) (irr : ∀ {v}, ¬ adj v v) :
    Same (table (machine n adj)) (graph n adj sym irr) vertex := by
  rw [vertex_eq]
  refine (block_lemma (card n (marks adj)) (islands n adj) (fins _) mem_fins ?_).comp
    ((card_tight pos).same.comp merge_tight.same)
  rintro s a b _ _ r ⟨c, _, k⟩ ⟨o, _⟩
  obtain rfl : a = 3 * s.val + 1 := r
  have : marks adj ((3 * s.val + 1) / 3) (b / 3) := o (by omega) c
  rw [show (3 * s.val + 1) / 3 = s.val by omega] at this
  exact k this

set_option linter.unusedVariables false in
/-- No board of the machine has a loose cell. -/
theorem machine_onePiece (pos : 0 < n) : OnePiece (machine n adj) := by
  have half : ∀ {i j : Bar ⊕ Fin (n - 1)}, (∀ a b, Closed (machine n adj) i j a b →
      Attached (machine n adj) i j a b) → ∀ a b, Closed (machine n adj) j i a b →
      Attached (machine n adj) j i a b := fun h a b c => (h b a c.swap).swap
  have noXY : ∀ {a b}, ¬ ∃ k, (islands n adj k).Covers .x .y a b := by
    rintro a b ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact Bar.noConfusion h
  have noYX : ∀ {a b}, ¬ ∃ k, (islands n adj k).Covers .y .x a b := by
    rintro a b ⟨k, ⟨_, h, _⟩ | ⟨_, h, _⟩⟩ <;> exact Bar.noConfusion h
  have noXZ : ∀ {a b}, ¬ ∃ k, (islands n adj k).Covers .x .z a b := by
    rintro a b ⟨k, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> exact Bar.noConfusion h
  -- the board between `x` and `y`
  have xy : ∀ a b, Closed (machine n adj) (.inl .x) (.inl .y) a b →
      Attached (machine n adj) (.inl .x) (.inl .y) a b := by
    have shut : ∀ {a b}, a ≤ 2 → b ≤ 3 * n - 2 → ¬ (a = 0 ∨ b % 3 = 1 ∨ (a = 2 ∧ b % 3 = 0)) →
        Closed (machine n adj) (.inl .x) (.inl .y) a b := fun l1 l2 h =>
      ⟨l1, l2, fun o => h (o.1.resolve_right noXY)⟩
    have last : ∀ {b}, b ≤ 3 * n - 2 → b % 3 = 2 →
        Attached (machine n adj) (.inl .x) (.inl .y) 1 b := fun l h =>
      .next (shut (by omega) l (by omega)) (.inr ⟨rfl, .inl rfl⟩)
        (.rim (shut (a := 2) (by omega) l (by omega)) (.inr (.inl rfl)))
    rintro a b ⟨l1, l2, h⟩
    have l1 : a ≤ 2 := l1
    have l2 : b ≤ 3 * n - 2 := l2
    have h : ¬ (a = 0 ∨ b % 3 = 1 ∨ (a = 2 ∧ b % 3 = 0)) := fun o => h ⟨.inl o, .inl trivial⟩
    have c := shut l1 l2 h
    by_cases h1 : a = 1
    · subst h1
      by_cases h2 : b % 3 = 2
      · exact last l2 h2
      · by_cases h3 : b = 0
        · exact .rim c (.inr (.inr (.inl h3)))
        · exact .next c (b' := b - 1) (.inl ⟨rfl, by omega⟩) (last (by omega) (by omega))
    · exact .rim c (.inr (.inl (by show a = 2; omega)))
  have xz : ∀ a b, Closed (machine n adj) (.inl .x) (.inl .z) a b →
      Attached (machine n adj) (.inl .x) (.inl .z) a b := by
    have shut : ∀ {a b}, a ≤ 2 → b ≤ 3 * n - 2 → ¬ (a = 2 ∨ b % 3 = 1 ∨ (a = 0 ∧ b % 3 = 0)) →
        Closed (machine n adj) (.inl .x) (.inl .z) a b := fun l1 l2 h =>
      ⟨l1, l2, fun o => h (o.1.resolve_right noXZ)⟩
    have last : ∀ {b}, b ≤ 3 * n - 2 → b % 3 = 2 →
        Attached (machine n adj) (.inl .x) (.inl .z) 1 b := fun l h =>
      .next (shut (by omega) l (by omega)) (.inr ⟨rfl, .inr rfl⟩)
        (.rim (shut (a := 0) (by omega) l (by omega)) (.inl rfl))
    rintro a b ⟨l1, l2, h⟩
    have l1 : a ≤ 2 := l1
    have l2 : b ≤ 3 * n - 2 := l2
    have h : ¬ (a = 2 ∨ b % 3 = 1 ∨ (a = 0 ∧ b % 3 = 0)) := fun o => h ⟨.inl o, .inl trivial⟩
    have c := shut l1 l2 h
    by_cases h1 : a = 1
    · subst h1
      by_cases h2 : b % 3 = 2
      · exact last l2 h2
      · by_cases h3 : b = 0
        · exact .rim c (.inr (.inr (.inl h3)))
        · exact .next c (b' := b - 1) (.inl ⟨rfl, by omega⟩) (last (by omega) (by omega))
    · exact .rim c (.inl (by omega))
  have yz : ∀ a b, Closed (machine n adj) (.inl .y) (.inl .z) a b →
      Attached (machine n adj) (.inl .y) (.inl .z) a b := by
    intro a b c
    have l1 : a ≤ 3 * n - 2 := c.1
    have l2 : b ≤ 3 * n - 2 := c.2.1
    refine .rim c ?_
    show a = 0 ∨ a = 3 * n - 2 ∨ b = 0 ∨ b = 3 * n - 2
    refine Classical.byContradiction fun no => c.2.2 ⟨?_, .inl trivial⟩
    by_cases h : a % 3 = 1 ∧ b % 3 = 1 ∧ ¬ marks adj (a / 3) (b / 3)
    · obtain ⟨h1, h2, h3⟩ := h
      exact .inr ⟨⟨a / 3, by omega⟩, .inl ⟨rfl, rfl, by show a = 3 * (a / 3) + 1; omega, h2,
        by omega, h3⟩⟩
    · exact .inl fun h1 h2 => Classical.byContradiction fun h3 => h ⟨h1, h2, h3⟩
  have side : ∀ (s : Fin (n - 1)) (i : Bar) a b, Closed (machine n adj) (.inr s) (.inl i) a b →
      Attached (machine n adj) (.inr s) (.inl i) a b := by
    intro s i a b c
    have : a ≤ 1 := c.1
    exact .rim c (by show a = 0 ∨ a = 1 ∨ b = 0 ∨ b = _; omega)
  rintro (i | s) (j | t) ne
  · cases i <;> cases j
    · exact absurd rfl ne
    · exact xy
    · exact xz
    · exact half xy
    · exact absurd rfl ne
    · exact yz
    · exact half xz
    · exact half yz
    · exact absurd rfl ne
  · exact half (side t i)
  · exact side s j
  · intro a b c
    exact absurd ⟨trivial, trivial⟩ c.2.2

/-- **Every simple graph with three visible bars and no loose wall.** Take any simple graph with the
vertices `0, ..., n-1`. There is a machine of bars with pair rules with three visible bars of 3,
`3n-1` and `3n-1` positions and `n-1` sliders of 2 positions. No board between two bars has a loose
closed cell. The machine plays the graph: each legal pose shows a vertex, which can be read from
the visible bars, and plays show walks, every walk can be played between any two poses over its
ends, and two plays are of the same kind exactly when their walks are. -/
theorem every_graph (n : Nat) (pos : 0 < n) (adj : Nat → Nat → Prop)
    (sym : ∀ {u v}, adj u v → adj v u) (irr : ∀ {v}, ¬ adj v v) :
    ∃ (N : Machine (Bar ⊕ Fin (n - 1))) (read : (Bar → Nat) → Nat),
      N.top (.inl .x) + 1 = 3 ∧ N.top (.inl .y) + 1 = 3 * n - 1 ∧ N.top (.inl .z) + 1 = 3 * n - 1 ∧
      (∀ s, N.top (.inr s) + 1 = 2) ∧ OnePiece N ∧
      Same (table N) (graph n adj sym irr) fun p => read (shown p) :=
  ⟨machine n adj, fun p => (place p).2, rfl, by show 3 * n - 2 + 1 = _; omega,
    by show 3 * n - 2 + 1 = _; omega, fun _ => rfl, machine_onePiece pos, by
      have := machine_same (adj := adj) pos sym irr
      rwa [vertex_eq] at this⟩

/-- The same in elementary words. Every legal pose shows a vertex, every vertex is shown, and from a
pose to another there is a play with exactly `k` changes of the vertex exactly when the graph has a
walk with `k` edges between the two vertices. -/
theorem every_graph_plain (n : Nat) (pos : 0 < n) (adj : Nat → Nat → Prop)
    (sym : ∀ {u v}, adj u v → adj v u) (irr : ∀ {v}, ¬ adj v v) :
    ∃ (N : Machine (Bar ⊕ Fin (n - 1))) (read : (Bar ⊕ Fin (n - 1) → Nat) → Nat),
      N.top (.inl .x) + 1 = 3 ∧ (∀ s, N.top (.inr s) + 1 = 2) ∧ OnePiece N ∧
      (∀ p, N.Legal p → read p < n) ∧ (∀ v, v < n → ∃ p, N.Legal p ∧ read p = v) ∧
      ∀ p q, N.Legal p → N.Legal q → ∀ k,
        ((∃ a, Walk (table N) p a q ∧ (seen read p a).length = k) ↔
          ∃ w, Walk (graph n adj sym irr) (read p) w (read q) ∧ w.length = k) := by
  have S := machine_same (adj := adj) pos sym irr
  exact ⟨machine n adj, vertex, rfl, fun _ => rfl, machine_onePiece pos, fun _ o => S.fit o,
    fun v h => S.fill v h, fun _ _ hp hq k => S.solutions hp hq k⟩

end Graphs

/-! ## Loops of two bars -/

section Flat

variable {C : Type}

/-- Any two plays with the same ends are of the same kind. -/
def Flat (A : Table X) : Prop := ∀ {x y a b}, Walk A x a y → Walk A x b y → Deform A x a b

/-- It is enough to contract closed plays. -/
theorem flat_of_closed {A : Table X} (h : ∀ x a, Walk A x a x → Deform A x a []) : Flat A := by
  intro x y a b k l
  obtain ⟨c, r, _, t⟩ := l.reverse
  have h1 : Deform A x (a ++ (c ++ b)) a := by
    simpa only [List.append_nil] using Deform.left k t
  have h2 : Deform A x (a ++ (c ++ b)) b := by
    simpa only [List.append_assoc, List.nil_append] using (h x _ (k.append r)).right b
  exact h1.symm.trans h2

/-- Each step acts on a set. Undoing a step undoes its action, and the two ways around a square act
alike. -/
structure Action (A : Table X) (f : X → X → C → C) : Prop where
  back : ∀ {x y}, A.ok x → A.ok y → A.step x y → ∀ k, f x y (f y x k) = k
  square : ∀ {x y z u}, A.ok x → A.ok y → A.ok z → A.ok u → A.square x y z u →
    ∀ k, f x y (f y z k) = f x u (f u z k)

/-- The action of a list of steps. -/
def act (f : X → X → C → C) : X → List X → C → C
  | _, [], k => k
  | x, y :: a, k => f x y (act f y a k)

/-- Plays of the same kind act alike. -/
theorem Action.same {A : Table X} {f : X → X → C → C} (h : Action A f) {x : X} {a b : List X}
    (d : Deform A x a b) : A.ok x → ∀ k, act f x a k = act f x b k := by
  induction d with
  | refl _ _ => exact fun _ _ => rfl
  | symm _ ih => exact fun o k => (ih o k).symm
  | trans _ _ i1 i2 => exact fun o k => (i1 o k).trans (i2 o k)
  | cons oy _ _ ih => exact fun _ k => congrArg (f _ _) (ih oy k)
  | back _ oy m => exact fun o _ => h.back o oy m _
  | square _ q oy oz ou => exact fun o _ => h.square o oy oz ou q _

open Classical in
/-- Every machine has an action in which a closed play from `x` that fixes a certain element can be
contracted. It acts on the kinds of closed plays from `x`. -/
theorem faithful {A : Table X} {x : X} (hx : A.ok x) :
    ∃ (C : Type) (f : X → X → C → C) (o : C), Action A f ∧
      ∀ a, Walk A x a x → act f x a o = o → Deform A x a [] := by
  have pick : ∀ y, ∃ g : List X × List X, (y = x → g = ([], [])) ∧ ((∃ a, Walk A x a y) →
      Walk A x g.1 y ∧ Walk A y g.2 x ∧ Deform A x (g.1 ++ g.2) [] ∧
        Deform A y (g.2 ++ g.1) []) := by
    intro y
    by_cases e : y = x
    · subst e; exact ⟨([], []), fun _ => rfl, fun _ => ⟨.stop hx, .stop hx, .refl _ _, .refl _ _⟩⟩
    · by_cases h : ∃ a, Walk A x a y
      · obtain ⟨a, w⟩ := h
        obtain ⟨b, h1, h2, h3⟩ := w.reverse
        exact ⟨(a, b), fun z => absurd z e, fun _ => ⟨w, h1, h2, h3⟩⟩
      · exact ⟨([], []), fun _ => rfl, fun z => absurd z h⟩
  obtain ⟨g, hg⟩ : ∃ g : X → List X × List X, ∀ y, (y = x → g y = ([], [])) ∧
      ((∃ a, Walk A x a y) → Walk A x (g y).1 y ∧ Walk A y (g y).2 x ∧
        Deform A x ((g y).1 ++ (g y).2) [] ∧ Deform A y ((g y).2 ++ (g y).1) []) :=
    ⟨fun y => Classical.choose (pick y), fun y => Classical.choose_spec (pick y)⟩
  have g0 : g x = ([], []) := (hg x).1 rfl
  let s : Setoid (List X) := ⟨Deform A x, .refl x, .symm, .trans⟩
  have next : ∀ {y z}, (∃ a, Walk A x a y) → A.ok z → A.step y z → ∃ a, Walk A x a z :=
    fun ⟨_, w⟩ oz m => ⟨_, w.append (.move w.last m (.stop oz))⟩
  let f : X → X → Quotient s → Quotient s := fun y z =>
    if h : (∃ a, Walk A x a y) ∧ A.ok z ∧ A.step y z then
      Quotient.lift (fun a => Quotient.mk s ((g y).1 ++ z :: ((g z).2 ++ a))) fun a b d =>
        Quotient.sound (Deform.left ((hg y).2 h.1).1 (.cons h.2.1 h.2.2
          (Deform.left ((hg z).2 (next h.1 h.2.1 h.2.2)).2.1 d)))
    else id
  have f1 : ∀ {y z}, (∃ a, Walk A x a y) → A.ok z → A.step y z → ∀ a,
      f y z (Quotient.mk s a) = Quotient.mk s ((g y).1 ++ z :: ((g z).2 ++ a)) := by
    intro y z h oz m a
    show (if h : _ then _ else _ : Quotient s → Quotient s) _ = _
    rw [dif_pos ⟨h, oz, m⟩]; rfl
  have f2 : ∀ {y z}, (¬ ∃ a, Walk A x a y) → ∀ k, f y z k = k := by
    intro y z h k
    show (if h : _ then _ else _ : Quotient s → Quotient s) _ = _
    rw [dif_neg fun z => h z.1]; rfl
  -- going to `z`, home and back to `z` is the same as going to `z`
  have pass : ∀ {y z} b, (∃ a, Walk A x a y) → A.ok z → A.step y z →
      Deform A x ((g y).1 ++ z :: ((g z).2 ++ ((g z).1 ++ b))) ((g y).1 ++ z :: b) := by
    intro y z b h oz m
    have := ((hg z).2 (next h oz m)).2.2.2.right b
    rw [List.append_assoc, List.nil_append] at this
    exact Deform.left ((hg y).2 h).1 (.cons oz m this)
  refine ⟨Quotient s, f, Quotient.mk s [], ⟨?_, ?_⟩, ?_⟩
  · intro y z oy oz m k
    by_cases h : ∃ a, Walk A x a y
    · refine Quotient.inductionOn k fun a => ?_
      rw [f1 (next h oz m) oy (A.sym m), f1 h oz m]
      refine Quotient.sound ((pass _ h oz m).trans ?_)
      have := ((hg y).2 h).2.2.1.right a
      rw [List.append_assoc, List.nil_append] at this
      exact (Deform.left ((hg y).2 h).1 (.back _ oz m)).trans this
    · rw [f2 h, f2 fun h' => h (next h' oy (A.sym m))]
  · intro p q r t op oq or' ot sq k
    obtain ⟨m1, m2, m3, m4⟩ := A.sides sq
    by_cases h : ∃ a, Walk A x a p
    · refine Quotient.inductionOn k fun a => ?_
      rw [f1 (next h oq m1) or' m2, f1 h oq m1, f1 (next h ot m3) or' m4, f1 h ot m3]
      exact Quotient.sound ((pass _ h oq m1).trans
        ((Deform.left ((hg p).2 h).1 (.square _ sq oq or' ot)).trans (pass _ h ot m3).symm))
    · rw [f2 h, f2 h, f2 fun h' => h (next h' op (A.sym m1)),
        f2 fun h' => h (next h' op (A.sym m3))]
  · have main : ∀ {y z a}, Walk A y a z → (∃ a, Walk A x a y) → ∀ b,
        act f y a (Quotient.mk s b) = Quotient.mk s ((g y).1 ++ (a ++ ((g z).2 ++ b))) := by
      intro y z a w
      induction w with
      | @stop y _ =>
        intro h b
        have := ((hg y).2 h).2.2.1.right b
        rw [List.append_assoc, List.nil_append] at this
        exact Quotient.sound this.symm
      | @move y t z a _ m w ih =>
        intro h b
        show f y t (act f t a _) = _
        rw [ih (next h w.first m) b, f1 h w.first m]
        exact Quotient.sound (pass _ h w.first m)
    intro a w e
    rw [main w ⟨[], .stop hx⟩, g0] at e
    have := Quotient.exact e
    simpa only [List.nil_append, List.append_nil] using this

end Flat

section Plane

variable {S : (J → Nat) → Prop} {c : J → Nat} {i j : J} {C : Type}

open Classical in
/-- Two bars `i` and `j` and a pose `c`. Along `i` it has at most the neighbours at `α` and `α'`, along
`j` at most those at `β` and `β'`. Suppose that the square with the corner `c` and the sides `α'` and
`β'` is not full. Then every action on `S` without `c` is part of an action on `S`. -/
theorem extend (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {α α' β β' : Nat} (αα : α ≠ α') (ββ : β ≠ β')
    (hi : ∀ u, S u → Slide i c u → u i = α ∨ u i = α')
    (hj : ∀ u, S u → Slide j c u → u j = β ∨ u j = β')
    (miss : ∀ u v w, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      u i = α' → w j = β' → False) {f : (J → Nat) → (J → Nat) → C → C}
    (h : Action (poses fun p => S p ∧ p ≠ c) f) :
    ∃ f', Action (poses S) f' ∧ ∀ y z, y ≠ c → z ≠ c → f' y z = f y z := by
  have moved : ∀ {k : J} {u v : J → Nat}, Slide k u v → u ≠ v := by
    rintro k u v m rfl; have := m.one; omega
  have ext : ∀ {u v : J → Nat}, u i = v i → u j = v j → u = v := by
    intro u v h1 h2; funext k
    rcases two k with rfl | rfl <;> assumption
  have ji := Ne.symm ij
  -- carry an action from one neighbour of `c` to the next around a square
  let Sq : (J → Nat) → (J → Nat) → (J → Nat) → Prop := fun u v w =>
    (S u ∧ u ≠ c) ∧ (S v ∧ v ≠ c) ∧ (S w ∧ w ≠ c) ∧ (∃ a, Slide a u v) ∧ ∃ a, Slide a v w
  let go : (C → C) → (J → Nat) → (J → Nat) → (J → Nat) → C → C := fun m u v w k =>
    if Sq u v w then m (f u v (f v w k)) else m k
  let un : (C → C) → (J → Nat) → (J → Nat) → (J → Nat) → C → C := fun m' u v w k =>
    if Sq u v w then f w v (f v u (m' k)) else m' k
  have flip : ∀ {u v : J → Nat}, (∃ a, Slide a u v) → ∃ a, Slide a v u := fun ⟨a, s⟩ => ⟨a, s.back⟩
  have pair : ∀ {m m' : C → C} (u v w), ((∀ k, m (m' k) = k) ∧ ∀ k, m' (m k) = k) →
      (∀ k, go m u v w (un m' u v w k) = k) ∧ ∀ k, un m' u v w (go m u v w k) = k := by
    intro m m' u v w ⟨h1, h2⟩
    by_cases q : Sq u v w
    · have g1 : ∀ k, go m u v w k = m (f u v (f v w k)) := fun _ => if_pos q
      have g2 : ∀ k, un m' u v w k = f w v (f v u (m' k)) := fun _ => if_pos q
      obtain ⟨su, sv, sw, e1, e2⟩ := q
      constructor
      · intro k; rw [g1, g2, h.back sv sw e2, h.back su sv e1, h1]
      · intro k; rw [g1, g2, h2, h.back sv su (flip e1), h.back sw sv (flip e2)]
    · have g1 : ∀ k, go m u v w k = m k := fun _ => if_neg q
      have g2 : ∀ k, un m' u v w k = m' k := fun _ => if_neg q
      exact ⟨fun k => by rw [g1, g2, h1], fun k => by rw [g1, g2, h2]⟩
  have law : ∀ (m : C → C) {u v w}, Sq u v w → ∀ k, go m u v w (f w v k) = m (f u v k) := by
    intro m u v w q k
    have g1 : ∀ k, go m u v w k = m (f u v (f v w k)) := fun _ => if_pos q
    rw [g1, h.back q.2.1 q.2.2.1 q.2.2.2.2]
  -- the neighbours in their order around `c`, starting at the gap
  let n0 : J → Nat := put j β' c
  let n1 : J → Nat := put i α c
  let n2 : J → Nat := put j β c
  let n3 : J → Nat := put i α' c
  let v1 : J → Nat := put i α (put j β' c)
  let v2 : J → Nat := put i α (put j β c)
  let v3 : J → Nat := put i α' (put j β c)
  let r0 : C → C := fun k => k
  let r1 := go r0 n0 v1 n1
  let r2 := go r1 n1 v2 n2
  let r3 := go r2 n2 v3 n3
  let l1 := un r0 n0 v1 n1
  let l2 := un l1 n1 v2 n2
  let l3 := un l2 n2 v3 n3
  have i0 : (∀ k, r0 (r0 k) = k) ∧ ∀ k, r0 (r0 k) = k := ⟨fun _ => rfl, fun _ => rfl⟩
  have i1 : (∀ k, r1 (l1 k) = k) ∧ ∀ k, l1 (r1 k) = k := pair n0 v1 n1 i0
  have i2 : (∀ k, r2 (l2 k) = k) ∧ ∀ k, l2 (r2 k) = k := pair n1 v2 n2 i1
  have i3 : (∀ k, r3 (l3 k) = k) ∧ ∀ k, l3 (r3 k) = k := pair n2 v3 n3 i2
  let m : (J → Nat) → C → C := fun u =>
    if u j = c j then (if u i = α then r1 else r3) else if u j = β' then r0 else r2
  let m' : (J → Nat) → C → C := fun u =>
    if u j = c j then (if u i = α then l1 else l3) else if u j = β' then r0 else l2
  have both : ∀ u, (∀ k, m u (m' u k) = k) ∧ ∀ k, m' u (m u k) = k := by
    intro u
    by_cases a1 : u j = c j
    · by_cases a2 : u i = α
      · have e1 : m u = r1 := (if_pos a1).trans (if_pos a2)
        have e2 : m' u = l1 := (if_pos a1).trans (if_pos a2)
        rw [e1, e2]; exact i1
      · have e1 : m u = r3 := (if_pos a1).trans (if_neg a2)
        have e2 : m' u = l3 := (if_pos a1).trans (if_neg a2)
        rw [e1, e2]; exact i3
    · by_cases a2 : u j = β'
      · have e1 : m u = r0 := (if_neg a1).trans (if_pos a2)
        have e2 : m' u = r0 := (if_neg a1).trans (if_pos a2)
        rw [e1, e2]; exact i0
      · have e1 : m u = r2 := (if_neg a1).trans (if_neg a2)
        have e2 : m' u = l2 := (if_neg a1).trans (if_neg a2)
        rw [e1, e2]; exact i2
  have mi1 := fun u => (both u).1
  have mi2 := fun u => (both u).2
  -- the law for a square that starts at `c` with a step along `i`
  have star0 : ∀ {u v w}, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      ∀ k, m u (f u v k) = m w (f w v k) := by
    intro u v w su sv sw s1 s2 s3 s4 k
    have a2 := s1.rest j ji
    have a3 := s2.rest i ij
    have a4 := s3.rest i ij
    have a5 := s4.rest j ji
    have a6 := s3.one
    have a7 := s1.one
    have nu := (moved s1).symm
    have nw := (moved s3).symm
    have nv : v ≠ c := fun z => by have := congrFun z i; omega
    have eu : ∀ {t}, u i = t → u = put i t c := fun {t} e => ext (by rw [put_same, e])
      (by rw [put_other ji, a2])
    have ew : ∀ {t}, w j = t → w = put j t c := fun {t} e => ext (by rw [put_other ij, a4])
      (by rw [put_same, e])
    have ev : ∀ {t t'}, u i = t → w j = t' → v = put i t (put j t' c) := fun {t t'} e e' =>
      ext (by rw [put_same, a3, e]) (by rw [put_other ji, put_same, a5, e'])
    have hu : m u = if u i = α then r1 else r3 := if_pos a2
    have hw : m w = if w j = β' then r0 else r2 := if_neg (by omega)
    have sq1 : Sq u v w := ⟨⟨su, nu⟩, ⟨sv, nv⟩, ⟨sw, nw⟩, ⟨j, s2⟩, ⟨i, s4.back⟩⟩
    have sq2 : Sq w v u := ⟨⟨sw, nw⟩, ⟨sv, nv⟩, ⟨su, nu⟩, ⟨i, s4⟩, ⟨j, s2.back⟩⟩
    rcases hi u su s1 with b1 | b1 <;> rcases hj w sw s3 with b2 | b2
    · rw [hu, hw, if_pos b1, if_neg (by omega)]
      have := law r1 sq1 k
      rw [eu b1, ew b2, ev b1 b2] at this ⊢
      exact this.symm
    · rw [hu, hw, if_pos b1, if_pos b2]
      have := law r0 sq2 k
      rw [eu b1, ew b2, ev b1 b2] at this ⊢
      exact this
    · rw [hu, hw, if_neg (by omega), if_neg (by omega)]
      have := law r2 sq2 k
      rw [eu b1, ew b2, ev b1 b2] at this ⊢
      exact this
    · exact (miss u v w su sv sw s1 s2 s3 s4 b1 b2).elim
  have star : ∀ {u v w a b}, a ≠ b → S u → S v → S w → Slide a c u → Slide b u v → Slide b c w →
      Slide a w v → ∀ k, m u (f u v k) = m w (f w v k) := by
    intro u v w a b ne su sv sw m1 m2 m3 m4 k
    rcases two a with rfl | rfl
    · obtain rfl : b = j := (two b).resolve_left (Ne.symm ne)
      exact star0 su sv sw m1 m2 m3 m4 k
    · obtain rfl : b = i := (two b).resolve_right (Ne.symm ne)
      exact (star0 sw sv su m3 m4 m1 m2 k).symm
  let f' : (J → Nat) → (J → Nat) → C → C := fun y z =>
    if y = c then m z else if z = c then m' y else f y z
  have f1 : ∀ z, f' c z = m z := fun z => if_pos rfl
  have f2 : ∀ {y}, y ≠ c → f' y c = m' y := fun {y} n => (if_neg n).trans (if_pos rfl)
  have f3 : ∀ {y z}, y ≠ c → z ≠ c → f' y z = f y z := fun {y z} n n' => (if_neg n).trans (if_neg n')
  refine ⟨f', ⟨?_, ?_⟩, fun y z n n' => f3 n n'⟩
  · rintro y z sy sz ⟨a, s⟩ k
    by_cases e1 : y = c
    · subst e1
      have n := (moved s).symm
      rw [f1, f2 n, mi1]
    · by_cases e2 : z = c
      · subst e2; rw [f1, f2 e1, mi2]
      · rw [f3 e1 e2, f3 e2 e1]
        exact h.back ⟨sy, e1⟩ ⟨sz, e2⟩ ⟨a, s⟩ k
  · rintro p q r t sp sq sr st ⟨a, b, ne, m1, m2, m3, m4⟩ k
    have pr : p ≠ r := by
      rintro rfl
      have := m1.one
      have := m2.rest a ne
      omega
    have qt : q ≠ t := by
      rintro rfl
      have := m1.one
      have := m3.rest a ne
      omega
    by_cases e1 : p = c
    · subst e1
      have n1 := (moved m1).symm; have n2 := (moved m3).symm
      rw [f1, f1, f3 n1 (Ne.symm pr), f3 n2 (Ne.symm pr)]
      exact star ne sq sr st m1 m2 m3 m4 k
    · by_cases e2 : q = c
      · subst e2
        have n1 := (moved m2).symm
        rw [f1, f2 e1, f3 e1 (Ne.symm qt), f3 (Ne.symm qt) n1]
        have := star ne sp st sr m1.back m3 m2 m4.back (f t r k)
        rw [h.back ⟨sr, n1⟩ ⟨st, Ne.symm qt⟩ ⟨a, m4.back⟩] at this
        rw [← this, mi2]
      · by_cases e3 : t = c
        · subst e3
          have n1 := (moved m4).symm
          rw [f1, f2 e1, f3 e1 e2, f3 e2 n1]
          have := star (Ne.symm ne) sp sq sr m3.back m1 m4 m2.back (f q r k)
          rw [h.back ⟨sr, n1⟩ ⟨sq, e2⟩ ⟨b, m2.back⟩] at this
          rw [← this, mi2]
        · by_cases e4 : r = c
          · subst e4
            rw [f2 e2, f2 e3, f3 e1 e2, f3 e1 e3]
            have := star (Ne.symm ne) sq sp st m2.back m1.back m4.back m3.back (f p q (m' q k))
            rw [h.back ⟨sq, e2⟩ ⟨sp, e1⟩ ⟨a, m1.back⟩, mi1] at this
            have := congrArg (m' t) this
            rw [mi2] at this
            rw [this, h.back ⟨sp, e1⟩ ⟨st, e3⟩ ⟨b, m3⟩]
          · rw [f3 e1 e2, f3 e2 e4, f3 e1 e3, f3 e3 e4]
            exact h.square ⟨sp, e1⟩ ⟨sq, e2⟩ ⟨sr, e4⟩ ⟨st, e3⟩ ⟨a, b, ne, m1, m2, m3, m4⟩ k

end Plane

section Corner

variable {S : (J → Nat) → Prop} {c : J → Nat} {i j : J}

/-- **Closing one more cell.** Two bars, and a pose `c` with one square around it that is not full.
If plays in `S` have no loop then plays in `S` without `c` have none. -/
theorem remove (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {α α' β β' : Nat} (αα : α ≠ α') (ββ : β ≠ β')
    (hi : ∀ u, S u → Slide i c u → u i = α ∨ u i = α')
    (hj : ∀ u, S u → Slide j c u → u j = β ∨ u j = β')
    (miss : ∀ u v w, S u → S v → S w → Slide i c u → Slide j u v → Slide j c w → Slide i w v →
      u i = α' → w j = β' → False) (flat : Flat (poses S)) :
    Flat (poses fun p => S p ∧ p ≠ c) := by
  refine flat_of_closed fun x a w => ?_
  obtain ⟨C, f, o, h, loyal⟩ := faithful (A := poses fun p => S p ∧ p ≠ c) w.first
  obtain ⟨f', h', same⟩ := extend ij two αα ββ hi hj miss h
  have big : Walk (poses S) x a x := Walk.mono (A := poses S) (S := fun p => S p ∧ p ≠ c)
    (T := S) (fun _ h => h.1) w
  have e1 := h'.same (flat big (.stop big.first)) big.first o
  have e2 : ∀ {y z b}, Walk (poses fun p => S p ∧ p ≠ c) y b z → ∀ k, act f' y b k = act f y b k := by
    intro y z b w
    induction w with
    | stop _ => exact fun _ => rfl
    | @move y t z b o _ w ih =>
      intro k
      show f' y t (act f' t b k) = f y t (act f t b k)
      rw [ih, same y t o.2 w.first.2]
  exact loyal a w ((e2 w o).symm.trans e1)

/-- The case of a pose with at most one neighbour along one of the two bars. -/
theorem remove_side (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) {e : Nat}
    (miss : ∀ u, S u → Slide i c u → u i = e) (flat : Flat (poses S)) :
    Flat (poses fun p => S p ∧ p ≠ c) :=
  remove ij two (α := e) (α' := e + 1) (β := c j + 1) (β' := c j - 1) (by omega) (by omega)
    (fun u su s => .inl (miss u su s)) (fun u _ s => by have := s.one; omega)
    (fun u _ _ su _ _ s _ _ _ e1 _ => by have := miss u su s; omega) flat

open Classical in
/-- The full board has no loop: push `j` down, then `i`. -/
theorem board_flat (ij : i ≠ j) (two : ∀ k, k = i ∨ k = j) (top : J → Nat) :
    Flat (poses fun p => ∀ k, p k ≤ top k) := by
  let rank : (J → Nat) → Nat := fun p => if p j = 0 then p i else top i + p j
  let f : (J → Nat) → J → Nat := fun p =>
    if p j = 0 then put i (p i - 1) p else put j (p j - 1) p
  have r1 : ∀ {p}, p j = 0 → rank p = p i ∧ f p = put i (p i - 1) p := fun h => ⟨if_pos h, if_pos h⟩
  have r2 : ∀ {p}, p j ≠ 0 → rank p = top i + p j ∧ f p = put j (p j - 1) p := fun h =>
    ⟨if_neg h, if_neg h⟩
  have ext : ∀ {u v : J → Nat}, u i = v i → u j = v j → u = v := by
    intro u v h1 h2; funext k
    rcases two k with rfl | rfl <;> assumption
  have ji := Ne.symm ij
  have small : ∀ {p : J → Nat} {k : J}, (∀ l, p l ≤ top l) → ∀ l, put k (p k - 1) p l ≤ top l := by
    intro p k h l
    by_cases e : l = k
    · rw [e, put_same]; have := h k; omega
    · rw [put_other e]; exact h l
  have s : Simple (poses fun p => ∀ k, p k ≤ top k) fun p => ∀ k, p k ≤ top k := by
    refine simple_of_rank (t := fun _ => 0) rank f (top i + top j) ?_ (fun _ => Nat.zero_le _)
      (if_pos rfl) ?_ ?_ ?_ ?_
    · intro p o
      have := o i; have := o j
      by_cases h : p j = 0
      · rw [(r1 h).1]; omega
      · rw [(r2 h).1]; omega
    · intro p _ e
      by_cases h : p j = 0
      · rw [(r1 h).1] at e; exact ext e h
      · rw [(r2 h).1] at e; omega
    · intro p o e
      have := o i
      by_cases h : p j = 0
      · rw [(r1 h).1] at e
        rw [(r1 h).1, (r1 h).2]
        refine ⟨small o, ?_, i, lower i p e⟩
        rw [(r1 (by rw [put_other ji]; exact h)).1, put_same]; omega
      · rw [(r2 h).1, (r2 h).2]
        refine ⟨small o, ?_, j, lower j p h⟩
        by_cases h' : put j (p j - 1) p j = 0
        · rw [(r1 h').1, put_other ij]; omega
        · rw [(r2 h').1, put_same]; omega
    · rintro p q o o' ⟨k, m⟩ lt
      have := o i; have := o' i; have := m.one
      by_cases h : p j = 0
      · rw [(r1 h).1] at lt
        rw [(r1 h).2]
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          rw [(r1 (e.trans h)).1] at lt
          exact ext (by rw [put_same]; omega) (by rw [put_other ji, e])
        · rw [(r2 (by omega)).1] at lt; omega
      · rw [(r2 h).1] at lt
        rw [(r2 h).2]
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          rw [(r2 (by rw [e]; exact h)).1, e] at lt; omega
        · have e := m.rest i ij
          refine ext (by rw [put_other ij, e]) ?_
          rw [put_same]
          by_cases h' : q k = 0
          · omega
          · rw [(r2 h').1] at lt; omega
    · rintro p q o o' ⟨k, m⟩ eq
      have := o i; have := o' i; have := m.one
      by_cases h : p j = 0
      · rw [(r1 h).1] at eq
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          rw [(r1 (e.trans h)).1] at eq; omega
        · rw [(r2 (by omega)).1] at eq; omega
      · rw [(r2 h).1] at eq
        rcases two k with rfl | rfl
        · have e := m.rest j ji
          have h' : q j ≠ 0 := by rw [e]; exact h
          rw [(r2 h).2, (r2 h').2]
          refine ⟨k, j, ij, m, lower j q h', lower j p h, ?_⟩
          rw [e]; exact slide_put _ m ij
        · by_cases h' : q k = 0
          · rw [(r1 h').1] at eq; omega
          · rw [(r2 h').1] at eq; omega
  intro u v a b k l
  exact s.flat k l

end Corner

section TwoBars

variable {M : Machine I} {x y : I} {a b : Nat}

open Classical in
/-- The pose with `x` at `a` and every other bar at `b`. -/
noncomputable def cell (x : I) (a b : Nat) : I → Nat := put x a fun _ => b

open Classical in
theorem cell_x : cell x a b x = a := by unfold cell; exact put_same _ _ _

open Classical in
theorem cell_y (xy : x ≠ y) : cell x a b y = b := by unfold cell; exact put_other (Ne.symm xy) _ _

theorem cell_eq (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) {p : I → Nat} (h1 : p x = a)
    (h2 : p y = b) : p = cell x a b := by
  funext k
  rcases two k with rfl | rfl
  · rw [h1, cell_x]
  · rw [h2, cell_y xy]

/-- Two cells share a side or a corner. -/
def Near (a b a' b' : Nat) : Prop :=
  Beside a b a' b' ∨ ((a' = a + 1 ∨ a = a' + 1) ∧ (b' = b + 1 ∨ b = b' + 1))

/-- The closed cell reaches the rim of its board through closed cells that share sides or corners. -/
inductive Tied (M : Machine I) (i j : I) : Nat → Nat → Prop
  | rim {a b} : Closed M i j a b → Rim M i j a b → Tied M i j a b
  | next {a b a' b'} : Closed M i j a b → Near a b a' b' → Tied M i j a' b' → Tied M i j a b

theorem Attached.tied (h : Attached M x y a b) : Tied M x y a b := by
  induction h with
  | rim c r => exact .rim c r
  | next c s _ ih => exact .next c (.inl s) ih

/-- Close a tied cell, after the chain of closed cells that ties it to the rim. -/
theorem peel (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (h : Tied M x y a b) :
    ∀ {S : (I → Nat) → Prop}, Flat (poses S) → (∀ p, S p → ∀ k, p k ≤ M.top k) →
      (∀ p, M.Legal p → S p) → ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) := by
  have done : ∀ {a b} {S : (I → Nat) → Prop}, Closed M x y a b → (∀ p, M.Legal p → S p) →
      Flat (poses fun p => S p ∧ p ≠ cell x a b) →
      ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) := by
    intro a b S c leg flat
    refine ⟨fun p => S p ∧ p ≠ cell x a b, flat, fun _ h => h.1,
      fun p o => ⟨leg p o, ?_⟩, fun h => h.2 rfl⟩
    rintro rfl
    have h1 := o.fit x y xy
    have h2 := o.fit y x (Ne.symm xy)
    rw [cell_x, cell_y xy] at h1 h2
    exact c.2.2 ⟨h1, h2⟩
  have cut : ∀ {a b} {S : (I → Nat) → Prop}, Closed M x y a b → Flat (poses S) →
      (∀ p, M.Legal p → S p) → (∃ (i j : I) (e : Nat), i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
        ∀ u, S u → Slide i (cell x a b) u → u i = e) →
      ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) := by
    rintro a b S c flat leg ⟨i, j, e, ij, two', miss⟩
    exact done c leg (remove_side ij two' miss flat)
  have two' : ∀ k, k = y ∨ k = x := fun k => (two k).symm
  have yx := Ne.symm xy
  have cx : ∀ {a b}, cell x a b x = a := cell_x
  have cy : ∀ {a b}, cell x a b y = b := cell_y xy
  induction h with
  | @rim a b c r =>
    intro S flat low leg
    refine cut c flat leg ?_
    rcases r with r | r | r | r
    · refine ⟨x, y, 1, xy, two, fun u _ m => ?_⟩
      have := m.one; rw [cx] at this; omega
    · refine ⟨x, y, a - 1, xy, two, fun u su m => ?_⟩
      have := m.one; rw [cx] at this; have := low u su x; omega
    · refine ⟨y, x, 1, yx, two', fun u _ m => ?_⟩
      have := m.one; rw [cy] at this; omega
    · refine ⟨y, x, b - 1, yx, two', fun u su m => ?_⟩
      have := m.one; rw [cy] at this; have := low u su y; omega
  | @next a b a' b' c s _ ih =>
    intro S flat low leg
    obtain ⟨S1, flat1, sub1, leg1, out⟩ := ih flat low leg
    suffices ∃ S' : (I → Nat) → Prop, Flat (poses S') ∧ (∀ p, S' p → S1 p) ∧
        (∀ p, M.Legal p → S' p) ∧ ¬ S' (cell x a b) by
      obtain ⟨S', h1, h2, h3, h4⟩ := this
      exact ⟨S', h1, fun p h => sub1 p (h2 p h), h3, h4⟩
    have bad : ∀ {u}, S1 u → u x = a' → u y = b' → False := fun {u} su h1 h2 =>
      out (cell_eq xy two h1 h2 ▸ su)
    have other : ∀ {t t' : Nat}, (t' = t + 1 ∨ t = t' + 1) →
        ∃ o, o ≠ t' ∧ ∀ u, (u = t + 1 ∨ t = u + 1) → u = o ∨ u = t' := by
      intro t t' h
      rcases h with h | h
      · exact ⟨t - 1, by omega, fun u _ => by omega⟩
      · exact ⟨t + 1, by omega, fun u _ => by omega⟩
    rcases s with s | ⟨s1, s2⟩
    rotate_left
    · obtain ⟨α, α1, α2⟩ := other s1
      obtain ⟨β, β1, β2⟩ := other s2
      refine done c leg1 (remove xy two α1 β1 (fun u _ m => α2 _ ?_) (fun u _ m => β2 _ ?_)
        (fun u v w _ sv _ _ m2 _ m4 e1 e2 => bad sv ((m2.rest x xy).trans e1)
          ((m4.rest y yx).trans e2)) flat1)
      · have := m.one; rw [cx] at this; exact this
      · have := m.one; rw [cy] at this; exact this
    refine cut c flat1 leg1 ?_
    rcases s with ⟨e, s | s⟩ | ⟨e, s | s⟩
    · refine ⟨y, x, b - 1, yx, two', fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest x xy
      rw [cy] at h1; rw [cx] at h2
      have : u y ≠ b' := fun z => bad su (by omega) z
      omega
    · refine ⟨y, x, b + 1, yx, two', fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest x xy
      rw [cy] at h1; rw [cx] at h2
      have : u y ≠ b' := fun z => bad su (by omega) z
      omega
    · refine ⟨x, y, a - 1, xy, two, fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest y yx
      rw [cx] at h1; rw [cy] at h2
      have : u x ≠ a' := fun z => bad su z (by omega)
      omega
    · refine ⟨x, y, a + 1, xy, two, fun u su m => ?_⟩
      have h1 := m.one; have h2 := m.rest y yx
      rw [cx] at h1; rw [cy] at h2
      have : u x ≠ a' := fun z => bad su z (by omega)
      omega

/-- All tied cells of a list can be closed one after the other. -/
theorem peel_all (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) :
    ∀ L : List (Nat × Nat), ∃ S : (I → Nat) → Prop, Flat (poses S) ∧
      (∀ p, S p → ∀ k, p k ≤ M.top k) ∧ (∀ p, M.Legal p → S p) ∧
      ∀ c, c ∈ L → Tied M x y c.1 c.2 → ¬ S (cell x c.1 c.2)
  | [] => ⟨_, board_flat xy two M.top, fun _ h => h, fun _ o => o.low,
      fun _ h => absurd h (List.not_mem_nil _)⟩
  | c :: L => by
    obtain ⟨S, h1, h2, h3, h4⟩ := peel_all M xy two L
    by_cases t : Tied M x y c.1 c.2
    · obtain ⟨S', k1, k2, k3, k4⟩ := peel xy two t h1 h2 h3
      refine ⟨S', k1, fun p h => h2 p (k2 p h), k3, fun d hd td => ?_⟩
      cases hd with
      | head => exact k4
      | tail _ hd => exact fun h => h4 d hd td (k2 _ h)
    · refine ⟨S, h1, h2, h3, fun d hd td => ?_⟩
      cases hd with
      | head => exact absurd td t
      | tail _ hd => exact h4 d hd td

/-- **Two bars without an island have no loop.** If every closed cell of the board of two bars
reaches the rim through closed cells that share sides or corners, then any two plays with the same
ends are of the same kind: one becomes the other by undoing steps at once and by exchanging steps
of the two bars across legal squares. -/
theorem no_island (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y)
    (whole : ∀ a b, Closed M x y a b → Tied M x y a b) : Flat (table M) := by
  obtain ⟨S, flat, low, leg, out⟩ := peel_all M xy two
    ((List.range (M.top x + 1)).bind fun a => (List.range (M.top y + 1)).map fun b => (a, b))
  have e : S = M.Legal := funext fun p => propext ⟨fun sp => ?_, leg p⟩
  · rw [e] at flat; exact @flat
  · refine Classical.byContradiction fun no => ?_
    have l1 := low p sp x
    have l2 := low p sp y
    have c : Closed M x y (p x) (p y) := by
      refine ⟨l1, l2, fun ⟨h1, h2⟩ => no ⟨low p sp, fun i j ne => ?_⟩⟩
      rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
      · exact absurd rfl ne
      · exact h1
      · exact h2
      · exact absurd rfl ne
    refine out (p x, p y) (List.mem_bind.2 ⟨p x, List.mem_range.2 (by omega),
      List.mem_map.2 ⟨p y, List.mem_range.2 (by omega), rfl⟩⟩) (whole _ _ c) ?_
    show S (cell x (p x) (p y))
    rw [← cell_eq xy two rfl rfl]; exact sp

/-- **Two bars with attached walls have no loop.** -/
theorem two_bars (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (whole : OnePiece M) :
    Flat (table M) := no_island M xy two fun a b c => (whole x y xy a b c).tied

open Classical in
/-- One bar alone has no loop. -/
theorem one_bar (M : Machine I) (one : ∀ k, k = x) : Flat (table M) := by
  have ext : ∀ {u v : I → Nat}, u x = v x → u = v := by
    intro u v h; funext k; rw [one k, h]
  have leg : ∀ {p : I → Nat}, p x ≤ M.top x → M.Legal p := fun {p} h =>
    ⟨fun k => by rw [one k]; exact h, fun i j ne => absurd ((one i).trans (one j).symm) ne⟩
  have s : Simple (table M) M.Legal := by
    refine simple_of_rank (t := fun _ => 0) (fun p => p x) (fun p => put x (p x - 1) p) (M.top x)
      (fun p o => o.low x) (leg (Nat.zero_le _)) rfl (fun p _ e => ext e) ?_ ?_ ?_
    · intro p o e
      have := o.low x
      refine ⟨leg (p := put x (p x - 1) p) (by rw [put_same]; omega), ?_, x, lower x p e⟩
      show put x (p x - 1) p x < p x
      rw [put_same]
      have : p x ≠ 0 := e
      omega
    · rintro p q _ _ ⟨k, m⟩ lt
      obtain rfl := one k
      have := m.one
      change q k < p k at lt
      exact ext (by show put k (p k - 1) p k = q k; rw [put_same]; omega)
    · rintro p q _ _ ⟨k, m⟩ eq
      obtain rfl := one k
      have := m.one
      change p k = q k at eq
      omega
  intro u v a b k l
  exact s.flat k l

end TwoBars

/-! ### Two bars around a post and three bars around nothing -/

section Loops

/-- A closed play that cannot be contracted. -/
def HasLoop (A : Table X) : Prop := ∃ x a, Walk A x a x ∧ ¬ Deform A x a []

theorem HasLoop.not_flat {A : Table X} (h : HasLoop A) : ¬ Flat A := by
  obtain ⟨x, a, w, n⟩ := h
  exact fun flat => n (flat w (.stop w.first))

/-- The board of three by three cells with a post in the middle. -/
def post : Machine Bool where
  top _ := 2
  ok
    | false, true => fun a b => ¬ (a = 1 ∧ b = 1)
    | _, _ => fun _ _ => True

/-- The ring of three bars with 2, 3 and 3 positions. -/
def ring : Machine Bar where
  top
    | .x => 1
    | .y => 2
    | .z => 2
  ok
    | .x, .y => fun a b => a = 0 ∨ b ≠ 1
    | .x, .z => fun a b => a = 1 ∨ b ≠ 1
    | _, _ => fun _ _ => True

/-- The pose of two bars. -/
def at2 (a b : Nat) : Bool → Nat
  | false => a
  | true => b

theorem post_legal {p : Bool → Nat} : (post).Legal p ↔
    p false ≤ 2 ∧ p true ≤ 2 ∧ ¬ (p false = 1 ∧ p true = 1) := by
  constructor
  · intro h; exact ⟨h.low false, h.low true, h.fit false true (by decide)⟩
  · rintro ⟨h1, h2, h3⟩
    constructor
    · rintro (_ | _)
      · exact h1
      · exact h2
    · rintro (_ | _) (_ | _) ne
      · exact absurd rfl ne
      · exact h3
      · trivial
      · exact absurd rfl ne

theorem ring_legal {p : Bar → Nat} : (ring).Legal p ↔ p .x ≤ 1 ∧ p .y ≤ 2 ∧ p .z ≤ 2 ∧
    (p .x = 0 ∨ p .y ≠ 1) ∧ (p .x = 1 ∨ p .z ≠ 1) := by
  constructor
  · intro h
    exact ⟨h.low .x, h.low .y, h.low .z, h.fit .x .y (by decide), h.fit .x .z (by decide)⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    constructor
    · rintro (_ | _ | _) <;> assumption
    · rintro (_ | _ | _) (_ | _ | _) ne <;> first | exact absurd rfl ne | assumption | trivial

/-- All closed cells of the ring lie on the rims. -/
theorem ring_onePiece : OnePiece ring := by
  rintro i j ne a b c
  refine .rim c ?_
  obtain ⟨l1, l2, h⟩ := c
  cases i <;> cases j
  · exact absurd rfl ne
  · have l1 : a ≤ 1 := l1
    show a = 0 ∨ a = 1 ∨ _ ∨ _; omega
  · have l1 : a ≤ 1 := l1
    show a = 0 ∨ a = 1 ∨ _ ∨ _; omega
  · have l2 : b ≤ 1 := l2
    show _ ∨ _ ∨ b = 0 ∨ b = 1; omega
  · exact absurd rfl ne
  · exact absurd ⟨trivial, trivial⟩ h
  · have l2 : b ≤ 1 := l2
    show _ ∨ _ ∨ b = 0 ∨ b = 1; omega
  · exact absurd ⟨trivial, trivial⟩ h
  · exact absurd rfl ne

/-- Count the passages through one gap. `low` and `high` are the two sides of the gap. If no legal
square contains the pose `high`, then plays of the same kind have the same count. -/
def count (low high : X → Bool) (x y : X) (k : Int) : Int :=
  if low x && high y then k + 1 else if high x && low y then k - 1 else k

theorem count_action {A : Table X} {low high : X → Bool} (apart : ∀ x, ¬ (low x = true ∧ high x = true))
    (free : ∀ {x y z u}, A.ok x → A.ok y → A.ok z → A.ok u → A.square x y z u →
      high x = false ∧ high y = false ∧ high z = false ∧ high u = false) :
    Action A (count low high) where
  back {x y} _ _ _ k := by
    have h1 := apart x; have h2 := apart y
    unfold count
    cases lx : low x <;> cases hx : high x <;> cases ly : low y <;> cases hy : high y <;>
      simp_all <;> omega
  square {x y z u} ox oy oz ou q k := by
    obtain ⟨h1, h2, h3, h4⟩ := free ox oy oz ou q
    unfold count
    simp [h1, h2, h3, h4]

theorem step2_x {a a' b : Nat} (h : a' = a + 1 ∨ a = a' + 1) : Slide false (at2 a b) (at2 a' b) :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

theorem step2_y {a b b' : Nat} (h : b' = b + 1 ∨ b = b' + 1) : Slide true (at2 a b) (at2 a b') :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

theorem slide_y {a b b' c : Nat} (h : b' = b + 1 ∨ b = b' + 1) :
    Slide .y (at3 a b c) (at3 a b' c) :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

theorem slide_z {a b c c' : Nat} (h : c' = c + 1 ∨ c = c' + 1) :
    Slide .z (at3 a b c) (at3 a b c') :=
  ⟨h, fun j ne => by cases j <;> first | exact absurd rfl ne | rfl⟩

/-- **Two bars around a post.** With a loose wall two bars can go around in a circle. -/
theorem post_loop : HasLoop (table post) := by
  refine ⟨at2 0 0, [at2 0 1, at2 0 2, at2 1 2, at2 2 2, at2 2 1, at2 2 0, at2 1 0, at2 0 0], ?_, ?_⟩
  · have ok : ∀ {a b}, a ≤ 2 → b ≤ 2 → ¬ (a = 1 ∧ b = 1) → (table post).ok (at2 a b) :=
      fun h1 h2 h3 => post_legal.2 ⟨h1, h2, h3⟩
    exact .move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega)) ⟨_, step2_x (by omega)⟩
      (.stop (ok (by omega) (by omega) (by omega))))))))))
  · intro d
    have act := count_action (A := table post) (low := fun p => p false == 0 && p true == 0)
      (high := fun p => p false == 0 && p true == 1) (by
        intro p; simp only [Bool.and_eq_true, beq_iff_eq]; omega) (by
        rintro p q r s op oq or' os ⟨i, j, ne, m1, m2, m3, m4⟩
        have h1 := post_legal.1 op; have h2 := post_legal.1 oq
        have h3 := post_legal.1 or'; have h4 := post_legal.1 os
        have a1 := m1.one; have a2 := m2.one; have a3 := m3.one; have a4 := m4.one
        have b1 := m1.rest j (Ne.symm ne); have b2 := m2.rest i ne
        have b3 := m3.rest i ne; have b4 := m4.rest j (Ne.symm ne)
        cases i <;> cases j
        · exact absurd rfl ne
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] <;> omega
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] <;> omega
        · exact absurd rfl ne)
    have := act.same d (post_legal.2 ⟨by decide, by decide, by decide⟩) 0
    exact absurd this (by decide)

/-- **Three bars around nothing.** With all walls attached three bars can go around in a circle. -/
theorem ring_loop : HasLoop (table ring) := by
  refine ⟨at3 0 0 0, [at3 0 1 0, at3 0 2 0, at3 1 2 0, at3 1 2 1, at3 1 2 2, at3 0 2 2, at3 0 1 2,
    at3 0 0 2, at3 1 0 2, at3 1 0 1, at3 1 0 0, at3 0 0 0], ?_, ?_⟩
  · have ok : ∀ {a b c}, a ≤ 1 → b ≤ 2 → c ≤ 2 → (a = 0 ∨ b ≠ 1) → (a = 1 ∨ c ≠ 1) →
        (table ring).ok (at3 a b c) := fun h1 h2 h3 h4 h5 => ring_legal.2 ⟨h1, h2, h3, h4, h5⟩
    exact .move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_y (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_z (by omega)⟩
      (.move (ok (by omega) (by omega) (by omega) (by omega) (by omega)) ⟨_, slide_x (by omega)⟩
      (.stop (ok (by omega) (by omega) (by omega) (by omega) (by omega))))))))))))))
  · intro d
    -- the pose `(0, 1, 0)` has legal neighbours along `y` only
    have only : ∀ {p q b}, (table ring).ok p → (table ring).ok q → Slide b p q →
        (p .x == 0 && p .y == 1) = true → b = .y := by
      intro p q b op oq m h
      have h1 := ring_legal.1 op; have h2 := ring_legal.1 oq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases slide_cases m with ⟨_, e1, e2, _⟩ | ⟨e, _⟩ | ⟨_, e1, e2, e3⟩
      · omega
      · exact e
      · omega
    have act := count_action (A := table ring) (low := fun p => p .x == 0 && p .y == 0 && p .z == 0)
      (high := fun p => p .x == 0 && p .y == 1 && p .z == 0) (by
        intro p; simp only [Bool.and_eq_true, beq_iff_eq]; omega) (by
        rintro p q r s op oq or' os ⟨i, j, ne, m1, m2, m3, m4⟩
        have no : ∀ {u v w : Bar → Nat} {a b : Bar}, (table ring).ok u → (table ring).ok v →
            (table ring).ok w → a ≠ b → Slide a u v → Slide b u w →
            (u .x == 0 && u .y == 1 && u .z == 0) = false := by
          intro u v w a b ou ov ow ab n1 n2
          refine Bool.eq_false_iff.2 fun h => ab ?_
          have h := (Bool.and_eq_true _ _ ▸ h).1
          exact (only ou ov n1 h).trans (only ou ow n2 h).symm
        exact ⟨no op oq os ne m1 m3, no oq op or' ne m1.back m2, no or' os oq ne m4.back m2.back,
          no os or' op ne m4 m3.back⟩)
    have := act.same d (ring_legal.2 ⟨by decide, by decide, by decide, by decide, by decide⟩) 0
    exact absurd this (by decide)

/-- **How many bars a loop needs.** One bar never has a loop. Two bars can have one, but only around
a loose wall. Three bars with attached walls can have one. So the least number of bars for a loop
is two with loose walls and three without them. -/
theorem bars_for_a_loop :
    (∀ (I : Type) (M : Machine I) (x : I), (∀ k, k = x) → ¬ HasLoop (table M)) ∧
    (∃ M : Machine Bool, HasLoop (table M)) ∧
    (∀ (I : Type) (M : Machine I) (x y : I), x ≠ y → (∀ k, k = x ∨ k = y) → OnePiece M →
      ¬ HasLoop (table M)) ∧
    ∃ M : Machine Bar, OnePiece M ∧ HasLoop (table M) :=
  ⟨fun _ M _ one h => h.not_flat (one_bar M one), ⟨post, post_loop⟩,
    fun _ M _ _ xy two whole h => h.not_flat (two_bars M xy two whole),
    ring, ring_onePiece, ring_loop⟩

end Loops

/-! ### Sliders keep every loop -/

section Keep

/-- A stand-in has a loop exactly when the machine for which it stands has one. -/
theorem loop_iff {Y : Type} {A : Table X} {B : Table Y} {r : X → Y} (h : Same A B r) :
    HasLoop A ↔ HasLoop B := by
  constructor
  · rintro ⟨x, a, w, n⟩
    exact ⟨r x, seen r x a, h.play w, fun d => n ((h.loops w (.stop w.first)).2 d)⟩
  · rintro ⟨y, w, k, n⟩
    obtain ⟨x, hx, rfl⟩ := h.fill y k.first
    obtain ⟨a, ha, e⟩ := h.lift hx hx k
    exact ⟨x, a, ha, fun d => n (e ▸ (h.loops ha (.stop hx)).1 d)⟩

/-- Replacing blocks by sliders neither adds the first loop nor removes the last one. -/
theorem slide_loop (M : Machine I) (B : K → Block I) (all : List K) (every : ∀ k, k ∈ all)
    (shut : Shut M B) : HasLoop (table (slide M B)) ↔ HasLoop (table M) :=
  loop_iff (block_lemma M B all every shut)

end Keep

/-! ### When two bars have a loop -/

section Island

/-- The sum of the first `n` values. -/
def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, g => total n g + g n

theorem total_add (g h : Nat → Int) : ∀ n, total n (fun i => g i + h i) = total n g + total n h
  | 0 => rfl
  | n + 1 => by
    show total n (fun i => g i + h i) + (g n + h n) = total n g + g n + (total n h + h n)
    rw [total_add g h n]; omega

theorem total_zero {g : Nat → Int} : ∀ n, (∀ i, i < n → g i = 0) → total n g = 0
  | 0, _ => rfl
  | n + 1, h => by
    show total n g + g n = 0
    rw [total_zero n fun i l => h i (by omega), h n (by omega)]; rfl

theorem total_swap (g : Nat → Nat → Int) (m : Nat) :
    ∀ n, total n (fun i => total m (g i)) = total m fun j => total n fun i => g i j
  | 0 => (total_zero m fun _ _ => rfl).symm
  | n + 1 => by
    show total n (fun i => total m (g i)) + total m (g n) =
      total m fun j => total n (fun i => g i j) + g n j
    rw [total_swap g m n, total_add]

theorem total_drop {g u : Nat → Int} : ∀ n, (∀ i, i < n → g i = u i - u (i + 1)) →
    total n g = u 0 - u n
  | 0, _ => by show (0 : Int) = _; omega
  | n + 1, h => by
    show total n g + g n = _
    rw [total_drop n fun i l => h i (by omega), h n (by omega)]; omega

theorem total_one {g : Nat → Int} {k : Nat} : ∀ n, k < n → (∀ i, i < n → i ≠ k → g i = 0) →
    total n g = g k
  | 0, l, _ => absurd l (Nat.not_lt_zero _)
  | n + 1, l, h => by
    show total n g + g n = _
    by_cases e : n = k
    · subst e; rw [total_zero n fun i l' => h i (by omega) (by omega)]; omega
    · rw [total_one n (by omega) fun i l' => h i (by omega), h n (by omega) e]; omega

theorem total_same {g h : Nat → Int} : ∀ n, (∀ i, i < n → g i = h i) → total n g = total n h
  | 0, _ => rfl
  | n + 1, e => by
    show total n g + g n = total n h + h n
    rw [total_same n fun i l => e i (by omega), e n (by omega)]

/-- Without loops, a count along steps that respects squares is a difference of heights. -/
theorem height {A : Table X} [Nonempty X] (flat : Flat A) {w : X → X → Int}
    (h : Action A fun p q k => k + w p q) :
    ∃ g : X → Int, ∀ p q, A.ok p → A.ok q → A.step p q → w p q = g p - g q := by
  let f : X → X → Int → Int := fun p q k => k + w p q
  let C : X → X → Prop := fun p q => ∃ a, Walk A p a q
  let rep : X → X := fun p => Classical.epsilon (C p)
  have path : ∀ p, A.ok p → ∃ a, Walk A p a (rep p) := fun p o =>
    Classical.epsilon_spec (p := C p) ⟨p, [], .stop o⟩
  have pick : ∀ p, ∃ v : Int, ∀ a, Walk A p a (rep p) → act f p a 0 = v := by
    intro p
    by_cases o : ∃ a, Walk A p a (rep p)
    · obtain ⟨a, u⟩ := o
      exact ⟨act f p a 0, fun b u' => h.same (flat u' u) u.first 0⟩
    · exact ⟨0, fun a u => absurd ⟨a, u⟩ o⟩
  refine ⟨fun p => (pick p).choose, fun p q op oq s => ?_⟩
  have same : C p = C q := funext fun r => propext
    ⟨fun ⟨a, u⟩ => ⟨p :: a, .move oq (A.sym s) u⟩, fun ⟨a, u⟩ => ⟨q :: a, .move op s u⟩⟩
  have e : rep p = rep q := congrArg Classical.epsilon same
  obtain ⟨b, u⟩ := path q oq
  have e1 := (pick q).choose_spec b u
  have e2 := (pick p).choose_spec (q :: b) (by rw [e]; exact .move op s u)
  have e3 : act f p (q :: b) 0 = act f q b 0 + w p q := rfl
  show w p q = (pick p).choose - (pick q).choose
  omega

/-- The count of a step from row `b` to row `b'` in column `a`: crossings of the half line that
starts at the cell `(a0, b0)` and runs between two rows. -/
def jump (a0 b0 a b b' : Nat) : Int :=
  if a0 < a then (if b' ≤ b0 then 0 else 1) - (if b ≤ b0 then 0 else 1) else 0

theorem jump_same {a0 b0 a b : Nat} : jump a0 b0 a b b = 0 := by
  unfold jump; rw [Int.sub_self]; split <;> rfl

theorem jump_back {a0 b0 a b b' : Nat} : jump a0 b0 a b' b + jump a0 b0 a b b' = 0 := by
  unfold jump
  repeat' split
  all_goals omega

theorem jump_square {a0 b0 a a' b b' : Nat} (h : a' = a + 1 ∨ a = a' + 1)
    (k : b' = b + 1 ∨ b = b' + 1) (n1 : ¬ (a = a0 ∧ b = b0)) (n2 : ¬ (a = a0 ∧ b' = b0))
    (n3 : ¬ (a' = a0 ∧ b = b0)) (n4 : ¬ (a' = a0 ∧ b' = b0)) :
    jump a0 b0 a' b b' = jump a0 b0 a b b' := by
  unfold jump
  repeat' split
  all_goals omega

theorem jump_up {a0 b0 a b : Nat} :
    jump a0 b0 a b (b + 1) - jump a0 b0 (a + 1) b (b + 1) = if a = a0 ∧ b = b0 then -1 else 0 := by
  unfold jump
  repeat' split
  all_goals omega

variable {M : Machine I} {x y : I} {a0 b0 : Nat}

theorem jump_action (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (c : Closed M x y a0 b0) :
    Action (table M) fun p q k => k + jump a0 b0 (p x) (p y) (q y) := by
  have yx := Ne.symm xy
  have out : ∀ {p}, M.Legal p → ¬ (p x = a0 ∧ p y = b0) := by
    rintro p o ⟨rfl, rfl⟩; exact c.2.2 ⟨o.fit x y xy, o.fit y x yx⟩
  constructor
  · rintro p q _ _ ⟨a, s⟩ k
    show k + jump a0 b0 (q x) (q y) (p y) + jump a0 b0 (p x) (p y) (q y) = k
    rcases two a with rfl | rfl
    · rw [s.rest y yx, jump_same, jump_same]; omega
    · rw [s.rest x xy]
      have := @jump_back a0 b0 (p x) (p a) (q a); omega
  · have main : ∀ {p q r t}, M.Legal p → M.Legal q → M.Legal r → M.Legal t → Slide x p q →
        Slide y q r → Slide y p t → Slide x t r →
        jump a0 b0 (q x) (q y) (r y) + jump a0 b0 (p x) (p y) (q y) =
          jump a0 b0 (t x) (t y) (r y) + jump a0 b0 (p x) (p y) (t y) := by
      intro p q r t op oq or ot s1 s2 s3 s4
      have n1 := out op; have n2 := out oq; have n3 := out or; have n4 := out ot
      have e1 := s1.rest y yx; have e2 := s2.rest x xy; have e3 := s3.rest x xy
      have e4 := s4.rest y yx
      rw [e1, jump_same, e4, jump_same]
      have := jump_square (a0 := a0) (b0 := b0) s1.one s3.one n1 (by rw [← e3]; exact n4)
        (by rw [← e1]; exact n2) (by rw [← e2, ← e4]; exact n3)
      omega
    rintro p q r t op oq or ot ⟨a, b, ne, s1, s2, s3, s4⟩ k
    show k + jump a0 b0 (q x) (q y) (r y) + jump a0 b0 (p x) (p y) (q y) =
      k + jump a0 b0 (t x) (t y) (r y) + jump a0 b0 (p x) (p y) (t y)
    rcases two a with rfl | rfl
    · obtain rfl : b = y := (two b).resolve_left (Ne.symm ne)
      have := main op oq or ot s1 s2 s3 s4; omega
    · obtain rfl : b = x := (two b).resolve_right (Ne.symm ne)
      have := main op ot or oq s3 s4 s1 s2; omega

theorem side {T T' : Prop} [Decidable T] [Decidable T'] {z : Int} (h1 : T → ¬ T' → z = 0)
    (h2 : T' → ¬ T → z = 0) : (if T then z else 0) = if T' then z else 0 := by
  by_cases a : T <;> by_cases b : T'
  · rw [if_pos a, if_pos b]
  · rw [if_pos a, if_neg b, h1 a b]
  · rw [if_neg a, if_pos b, h2 b a]
  · rw [if_neg a, if_neg b]

open Classical in
/-- **An island gives a loop.** If some closed cell of the board of two bars does not reach the rim
through closed cells that share sides or corners, then the machine has a loop. -/
theorem island (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) (c : Closed M x y a0 b0)
    (n : ¬ Tied M x y a0 b0) : ¬ Flat (table M) := by
  intro flat
  have yx := Ne.symm xy
  haveI : Nonempty (I → Nat) := ⟨fun _ => 0⟩
  obtain ⟨g, hg⟩ := height flat (jump_action (a0 := a0) (b0 := b0) xy two c)
  let In : Nat → Nat → Prop := fun a b => Closed M x y a b ∧ ¬ Tied M x y a b
  let Op : Nat → Nat → Prop := fun a b => M.Legal (cell x a b)
  let T : Nat → Nat → Prop := fun a b => In a b ∨ In (a + 1) b ∨ In a (b + 1) ∨ In (a + 1) (b + 1)
  let φ : Nat → Nat → Int := fun a b => g (cell x a b)
  let hz : Nat → Nat → Int := fun a b => φ a b - φ (a + 1) b
  let vt : Nat → Nat → Int := fun a b => φ a b - φ a (b + 1) - jump a0 b0 a b (b + 1)
  have inner : ∀ {a b}, In a b → (1 ≤ a ∧ a < M.top x) ∧ 1 ≤ b ∧ b < M.top y := by
    intro a b h
    have r : ¬ Rim M x y a b := fun r => h.2 (.rim h.1 r)
    have h1 := h.1.1; have h2 := h.1.2.1
    unfold Rim at r; omega
  have shut : ∀ {a b}, a ≤ M.top x → b ≤ M.top y → ¬ Op a b → Closed M x y a b := by
    intro a b l1 l2 no
    refine ⟨l1, l2, fun ⟨h1, h2⟩ => no ⟨fun k => ?_, fun i j ne => ?_⟩⟩
    · rcases two k with rfl | rfl
      · rw [cell_x]; exact l1
      · rw [cell_y xy]; exact l2
    · rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
      · exact absurd rfl ne
      · rw [cell_x, cell_y xy]; exact h1
      · rw [cell_x, cell_y xy]; exact h2
      · exact absurd rfl ne
  have near : ∀ {a b a' b'}, In a b → (a' = a ∨ a' = a + 1 ∨ a = a' + 1) →
      (b' = b ∨ b' = b + 1 ∨ b = b' + 1) → ¬ In a' b' → Op a' b' := by
    intro a b a' b' h h1 h2 no
    have i := inner h
    refine Classical.byContradiction fun o => ?_
    have c' := shut (by omega) (by omega) o
    have t : Tied M x y a' b' := Classical.byContradiction fun t => no ⟨c', t⟩
    by_cases e : a' = a ∧ b' = b
    · rw [e.1, e.2] at t; exact h.2 t
    · exact h.2 (.next h.1 (by unfold Near Beside; omega) t)
  have touch : ∀ {a b a' b'}, T a b → (a' = a ∨ a' = a + 1) → (b' = b ∨ b' = b + 1) →
      ¬ In a' b' → Op a' b' := by
    intro a b a' b' t h1 h2 no
    rcases t with t | t | t | t <;> exact near t (by omega) (by omega) no
  have hzero : ∀ {a b}, Op a b → Op (a + 1) b → hz a b = 0 := by
    intro a b o o'
    have := hg _ _ o o' ⟨x, .inl (by rw [cell_x, cell_x]), fun j ne => by
      obtain rfl := (two j).resolve_left ne
      rw [cell_y xy, cell_y xy]⟩
    rw [cell_y xy, cell_y xy, jump_same] at this
    show g _ - g _ = 0
    omega
  have vzero : ∀ {a b}, Op a b → Op a (b + 1) → vt a b = 0 := by
    intro a b o o'
    have := hg _ _ o o' ⟨y, .inl (by rw [cell_y xy, cell_y xy]), fun j ne => by
      obtain rfl := (two j).resolve_right ne
      rw [cell_x, cell_x]⟩
    rw [cell_x, cell_y xy, cell_y xy] at this
    show g _ - g _ - _ = 0
    omega
  let A := M.top x
  let B := M.top y
  -- the sum along the columns
  have s1 : total A (fun a => total B fun b => (if T a b then hz a b else 0) -
      if T a b then hz a (b + 1) else 0) = 0 := by
    refine total_zero _ fun a _ => ?_
    rw [total_drop (u := fun b => if T a b then hz a b else 0) B fun b _ => ?_]
    · have e1 : (if T a 0 then hz a 0 else 0) = 0 := by
        by_cases t : T a 0
        · rw [if_pos t]
          exact hzero (touch t (.inl rfl) (.inl rfl) fun h => by have := inner h; omega)
            (touch t (.inr rfl) (.inl rfl) fun h => by have := inner h; omega)
        · rw [if_neg t]
      have e2 : (if T a B then hz a B else 0) = 0 := by
        refine if_neg fun t => ?_
        rcases t with t | t | t | t <;> · have := inner t; omega
      show (if T a 0 then hz a 0 else 0) - (if T a B then hz a B else 0) = 0
      rw [e1, e2]; rfl
    · show _ - _ = _ - if T a (b + 1) then hz a (b + 1) else 0
      rw [side (T := T a b) (T' := T a (b + 1)) (z := hz a (b + 1))]
      · intro t t'
        exact hzero (touch t (.inl rfl) (.inr rfl) fun h => t' (.inl h))
          (touch t (.inr rfl) (.inr rfl) fun h => t' (.inr (.inl h)))
      · intro t t'
        exact hzero (touch t (.inl rfl) (.inl rfl) fun h => t' (.inr (.inr (.inl h))))
          (touch t (.inr rfl) (.inl rfl) fun h => t' (.inr (.inr (.inr h))))
  have s2 : total B (fun b => total A fun a => (if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0) = 0 := by
    refine total_zero _ fun b _ => ?_
    rw [total_drop (u := fun a => if T a b then vt a b else 0) A fun a _ => ?_]
    · have e1 : (if T 0 b then vt 0 b else 0) = 0 := by
        by_cases t : T 0 b
        · rw [if_pos t]
          exact vzero (touch t (.inl rfl) (.inl rfl) fun h => by have := inner h; omega)
            (touch t (.inl rfl) (.inr rfl) fun h => by have := inner h; omega)
        · rw [if_neg t]
      have e2 : (if T A b then vt A b else 0) = 0 := by
        refine if_neg fun t => ?_
        rcases t with t | t | t | t <;> · have := inner t; omega
      show (if T 0 b then vt 0 b else 0) - (if T A b then vt A b else 0) = 0
      rw [e1, e2]; rfl
    · show _ - _ = _ - if T (a + 1) b then vt (a + 1) b else 0
      rw [side (T := T a b) (T' := T (a + 1) b) (z := vt (a + 1) b)]
      · intro t t'
        exact vzero (touch t (.inr rfl) (.inl rfl) fun h => t' (.inl h))
          (touch t (.inr rfl) (.inr rfl) fun h => t' (.inr (.inr (.inl h))))
      · intro t t'
        exact vzero (touch t (.inl rfl) (.inl rfl) fun h => t' (.inr (.inl h)))
          (touch t (.inl rfl) (.inr rfl) fun h => t' (.inr (.inr (.inr h))))
  -- the same sum, square by square
  have here : In a0 b0 := ⟨c, n⟩
  have i0 := inner here
  rw [← total_swap] at s2
  have s3 := total_add (fun a => total B fun b => (if T a b then hz a b else 0) -
      if T a b then hz a (b + 1) else 0) (fun a => total B fun b => -((if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0)) A
  have neg : ∀ (g : Nat → Int) m, total m (fun b => - g b) = - total m g := by
    intro g m
    induction m with
    | zero => rfl
    | succ m ih => show total m (fun b => - g b) + - g m = - (total m g + g m); rw [ih]; omega
  have s4 : total A (fun a => total B fun b => -((if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0)) = 0 := by
    rw [total_same A fun a _ => neg (fun b => (if T a b then vt a b else 0) -
      if T a b then vt (a + 1) b else 0) B, neg, s2]; rfl
  rw [s1, s4, total_same A fun a _ => (total_add _ _ B).symm] at s3
  have cellsum : ∀ a b, ((if T a b then hz a b else 0) - if T a b then hz a (b + 1) else 0) +
      -((if T a b then vt a b else 0) - if T a b then vt (a + 1) b else 0) =
      if a = a0 ∧ b = b0 then -1 else 0 := by
    intro a b
    by_cases t : T a b
    · rw [if_pos t, if_pos t, if_pos t, if_pos t, ← @jump_up a0 b0 a b]
      show (φ a b - φ (a + 1) b) - (φ a (b + 1) - φ (a + 1) (b + 1)) +
        -((φ a b - φ a (b + 1) - jump a0 b0 a b (b + 1)) -
          (φ (a + 1) b - φ (a + 1) (b + 1) - jump a0 b0 (a + 1) b (b + 1))) = _
      omega
    · rw [if_neg t, if_neg t, if_neg t, if_neg t, if_neg]
      · rfl
      · rintro ⟨rfl, rfl⟩; exact t (.inl here)
  rw [total_same A fun a _ => total_same B fun b _ => cellsum a b,
    total_one A i0.1.2 fun a _ ne => total_zero B fun b _ => if_neg fun e => ne e.1,
    total_one B i0.2.2 fun b _ ne => if_neg fun e => ne e.2, if_pos ⟨rfl, rfl⟩] at s3
  omega

/-- **When two bars have a loop.** Exactly when their board has an island: a closed cell that does
not reach the rim through closed cells that share sides or corners. -/
theorem two_bars_loop (M : Machine I) (xy : x ≠ y) (two : ∀ k, k = x ∨ k = y) :
    HasLoop (table M) ↔ ∃ a b, Closed M x y a b ∧ ¬ Tied M x y a b := by
  constructor
  · intro l
    refine Classical.byContradiction fun no => l.not_flat (no_island M xy two fun a b c => ?_)
    exact Classical.byContradiction fun t => no ⟨a, b, c, t⟩
  · rintro ⟨a, b, c, t⟩
    refine Classical.byContradiction fun no => island M xy two c t ?_
    exact flat_of_closed fun x a w => Classical.byContradiction fun d => no ⟨x, a, w, d⟩

end Island

end HoleFreeBars
