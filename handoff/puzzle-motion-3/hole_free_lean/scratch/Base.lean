-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StandIn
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
  rcases slide_cases m with ⟨e, _⟩ | ⟨-, e1, e2, e3⟩ | ⟨-, e1, e2, e3⟩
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
end Card

/-! ## Two bars with attached walls have no loops -/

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
end HoleFreeBars
