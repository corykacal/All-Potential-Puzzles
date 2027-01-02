/-!
Machines that stand in for other machines.

A `Table` lists legal poses, single moves and squares. A square says that two moves can be made in
either order. `Same A B r` says that the table `A` plays the table `B` through the reading `r`.
Plays show plays, every play can be played between any two poses over its ends, and two plays are
of the same kind exactly when the plays that they show are.

* `Tight.same`: a list of local conditions gives `Same`.
* `Same.comp`: stand-ins can be stacked.
* `Tight.couple`: a tight reading stays tight when the same surroundings are added on both sides.
* `round_tight`: a part on a graph may be replaced by a part on the cells of the graph. An edge
  cell has to fit whatever both of its ends have to fit.
* `substitution`: the two together. If a machine reads the cells of a graph, then it can stand in
  for a part that moves on the graph, in any surroundings.
-/
namespace Tracks

variable {X Y Z : Type}

/-! ### Tables, walks and kinds of walks -/

/-- Legal poses, single moves, and squares. In `square x y z u` the ways `x y z` and `x u z` make
the same two moves in the two orders. -/
structure Table (X : Type) where
  ok : X → Prop
  step : X → X → Prop
  square : X → X → X → X → Prop
  sym : ∀ {x y}, step x y → step y x
  irr : ∀ {x}, ¬ step x x
  sides : ∀ {x y z u}, square x y z u → step x y ∧ step y z ∧ step x u ∧ step u z

/-- A walk through legal poses. The list holds the poses after the first one. -/
inductive Walk (A : Table X) : X → List X → X → Prop
  | stop {x} : A.ok x → Walk A x [] x
  | move {x y z a} : A.ok x → A.step x y → Walk A y a z → Walk A x (y :: a) z

/-- Two walks from `x` are of the same kind. A move and its undo may be cancelled or put in. Two
moves may be swapped across a legal square. -/
inductive Deform (A : Table X) : X → List X → List X → Prop
  | refl (x a) : Deform A x a a
  | symm {x a b} : Deform A x a b → Deform A x b a
  | trans {x a b c} : Deform A x a b → Deform A x b c → Deform A x a c
  | cons {x y a b} : A.ok y → A.step x y → Deform A y a b → Deform A x (y :: a) (y :: b)
  | back {x y} (a) : A.ok y → A.step x y → Deform A x (y :: x :: a) a
  | square {x y z u} (a) : A.square x y z u → A.ok y → A.ok z → A.ok u →
      Deform A x (y :: z :: a) (u :: z :: a)

/-- The same table with other legal poses. -/
def Table.on (A : Table X) (S : X → Prop) : Table X where
  ok := S
  step := A.step
  square := A.square
  sym := A.sym
  irr := A.irr
  sides := A.sides

section Walks

variable {A : Table X} {S T : X → Prop} {x y z : X} {a b c : List X}

theorem Walk.first (h : Walk A x a y) : A.ok x := by
  cases h <;> assumption

theorem Walk.last (h : Walk A x a y) : A.ok y := by
  induction h with
  | stop ok => exact ok
  | move _ _ _ ih => exact ih

theorem Walk.append (h : Walk A x a y) (k : Walk A y b z) : Walk A x (a ++ b) z := by
  induction h with
  | stop _ => exact k
  | move ok m _ ih => exact .move ok m (ih k)

theorem Walk.mono (f : ∀ x, S x → T x) (h : Walk (A.on S) x a y) : Walk (A.on T) x a y := by
  induction h with
  | stop ok => exact .stop (f _ ok)
  | move ok m _ ih => exact .move (f _ ok) m ih

theorem Deform.mono (f : ∀ x, S x → T x) (h : Deform (A.on S) x a b) : Deform (A.on T) x a b := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih => exact .cons (f _ ok) m ih
  | back _ ok m => exact .back _ (f _ ok) m
  | square _ q oy oz ou => exact .square _ q (f _ oy) (f _ oz) (f _ ou)

/-- The same walk can be put in front of both sides. -/
theorem Deform.left (h : Walk A x a y) (k : Deform A y b c) : Deform A x (a ++ b) (a ++ c) := by
  induction h with
  | stop _ => exact k
  | move _ m w ih => exact .cons w.first m (ih k)

/-- The same walk can be put behind both sides. -/
theorem Deform.right (c : List X) (h : Deform A x a b) : Deform A x (a ++ c) (b ++ c) := by
  induction h with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons ok m _ ih => exact .cons ok m ih
  | back _ ok m => exact .back _ ok m
  | square _ q oy oz ou => exact .square _ q oy oz ou

/-- Walks of the same kind have the same end. -/
theorem Deform.walk (h : Deform A x a b) : ∀ y, Walk A x a y ↔ Walk A x b y := by
  induction h with
  | refl _ _ => exact fun _ => Iff.rfl
  | symm _ ih => exact fun y => (ih y).symm
  | trans _ _ ih1 ih2 => exact fun y => (ih1 y).trans (ih2 y)
  | cons _ _ _ ih =>
    intro y
    constructor
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).1 w)
    · intro w
      cases w with
      | move ok m w => exact .move ok m ((ih y).2 w)
  | back a oy m =>
    intro y
    constructor
    · intro w
      cases w with
      | move _ _ w =>
        cases w with
        | move _ _ w => exact w
    · intro w
      exact .move w.first m (.move oy (A.sym m) w)
  | square a q oy _ ou =>
    obtain ⟨m1, m2, m3, m4⟩ := A.sides q
    intro y
    constructor
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok m3 (.move ou m4 w)
    · intro w
      cases w with
      | move ok _ w =>
        cases w with
        | move _ _ w => exact .move ok m1 (.move oy m2 w)

/-- Every walk can be walked back. -/
theorem Walk.reverse (h : Walk A x a y) :
    ∃ b, Walk A y b x ∧ Deform A x (a ++ b) [] ∧ Deform A y (b ++ a) [] := by
  induction h with
  | stop ok => exact ⟨[], .stop ok, .refl _ _, .refl _ _⟩
  | @move c x e a ok m w ih =>
    obtain ⟨b, r, s, t⟩ := ih
    have step : Walk A x [c] c := .move w.first (A.sym m) (.stop ok)
    refine ⟨b ++ [c], r.append step, ?_, ?_⟩
    · have := (Deform.cons w.first m (s.right [c])).trans (.back [] w.first m)
      simpa only [List.cons_append, List.append_assoc, List.nil_append] using this
    · have := (Deform.left r (Deform.back a ok (A.sym m))).trans t
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using this

/-- A common tail can be cancelled. -/
theorem Deform.cancel (k : Walk A y c z) (h : Walk A x a y) (h' : Walk A x b y)
    (d : Deform A x (a ++ c) (b ++ c)) : Deform A x a b := by
  obtain ⟨e, _, p, _⟩ := k.reverse
  have h1 : Deform A x (a ++ (c ++ e)) a := by
    simpa only [List.append_nil] using Deform.left h p
  have h2 : Deform A x (b ++ (c ++ e)) b := by
    simpa only [List.append_nil] using Deform.left h' p
  have h3 := d.right e
  rw [List.append_assoc, List.append_assoc] at h3
  exact h1.symm.trans (h3.trans h2)

end Walks

/-! ### Sets of poses without holes -/

/-- A nonempty set of poses in which any two poses are joined and any two walks with the same ends
are of the same kind. Everything happens inside the set. -/
structure Simple (A : Table X) (S : X → Prop) : Prop where
  some : ∃ x, S x
  joined : ∀ {x y}, S x → S y → ∃ a, Walk (A.on S) x a y
  flat : ∀ {x y a b}, Walk (A.on S) x a y → Walk (A.on S) x b y → Deform (A.on S) x a b

section Simples

variable {A : Table X} {S T : X → Prop}

theorem Simple.congr (h : Simple A S) (e : ∀ x, S x ↔ T x) : Simple A T := by
  have : S = T := funext fun x => propext (e x)
  exact this ▸ h

/-- One pose alone is simple. -/
theorem Simple.point {t : X} (ht : S t) (one : ∀ x, S x → x = t) : Simple A S := by
  have empty : ∀ {x a y}, Walk (A.on S) x a y → a = [] := by
    intro x a y w
    cases w with
    | stop _ => rfl
    | move o m w =>
      have e := one _ o
      have e' := one _ w.first
      subst e
      rw [e'] at m
      exact absurd m A.irr
  refine ⟨⟨t, ht⟩, fun hx hy => ?_, fun h k => ?_⟩
  · rw [one _ hx, one _ hy]; exact ⟨[], .stop ht⟩
  · rw [empty h, empty k]; exact .refl _ _

open Classical in
/-- **Pushing.** Let `f` push every pose of `S` by at most one move into the part `T`. Whenever a
move leads from `x` to `y`, either both are pushed to the same pose and one of them is there
already, or both rest, or the four poses form a square. If `T` is simple then so is `S`. -/
theorem Simple.push (h : Simple A T) (sub : ∀ x, T x → S x) (f : X → X) (into : ∀ x, S x → T (f x))
    (near : ∀ x, S x → f x = x ∨ A.step x (f x))
    (move : ∀ x y, S x → S y → A.step x y → (f x = f y ∧ (f x = x ∨ f y = y)) ∨
      (f x = x ∧ f y = y) ∨ A.square x y (f y) (f x)) : Simple A S := by
  let c : X → List X := fun x => if f x = x then [] else [f x]
  have way : ∀ x, S x → Walk (A.on S) x (c x) (f x) := by
    intro x hx
    show Walk (A.on S) x (if f x = x then [] else [f x]) (f x)
    by_cases e : f x = x
    · rw [if_pos e, e]; exact .stop hx
    · rw [if_neg e]
      exact .move hx ((near x hx).resolve_left e) (.stop (sub _ (into x hx)))
  have rung : ∀ x y, S x → S y → A.step x y → ∃ w, Walk (A.on T) (f x) w (f y) ∧
      Deform (A.on S) x (c x ++ w) (y :: c y) := by
    intro x y hx hy m
    have ne : x ≠ y := fun e => A.irr (e ▸ m)
    show ∃ w, _ ∧ Deform (A.on S) x ((if f x = x then [] else [f x]) ++ w)
      (y :: if f y = y then [] else [f y])
    rcases move x y hx hy m with ⟨e, k | k⟩ | ⟨k, l⟩ | q
    · refine ⟨[], ?_, ?_⟩
      · rw [← e]; exact .stop (into x hx)
      · have n : ¬ f y = y := fun z => ne (k.symm.trans (e.trans z))
        rw [if_pos k, if_neg n, ← e, k]
        exact (Deform.back (A := A.on S) [] hy m).symm
    · refine ⟨[], ?_, ?_⟩
      · rw [← e]; exact .stop (into x hx)
      · have n : ¬ f x = x := fun z => ne (z.symm.trans (e.trans k))
        rw [if_neg n, if_pos k, e, k]
        exact .refl _ _
    · refine ⟨[f y], ?_, ?_⟩
      · refine .move (into x hx) ?_ (.stop (into y hy))
        rw [k, l]; exact m
      · rw [if_pos k, if_pos l, l]; exact .refl _ _
    · obtain ⟨_, m2, m3, m4⟩ := A.sides q
      refine ⟨[f y], .move (into x hx) m4 (.stop (into y hy)), ?_⟩
      have n1 : ¬ f x = x := fun z => A.irr (by rw [z] at m3; exact m3)
      have n2 : ¬ f y = y := fun z => A.irr (by rw [z] at m2; exact m2)
      rw [if_neg n1, if_neg n2]
      exact (Deform.square (A := A.on S) [] q hy (sub _ (into y hy)) (sub _ (into x hx))).symm
  have project : ∀ {x a y}, Walk (A.on S) x a y → ∃ w, Walk (A.on T) (f x) w (f y) ∧
      Deform (A.on S) x (c x ++ w) (a ++ c y) := by
    intro x a y w
    induction w with
    | @stop x o =>
      refine ⟨[], .stop (into x o), ?_⟩
      rw [List.append_nil]; exact .refl _ _
    | @move x y z a o m w ih =>
      have o : S x := o
      obtain ⟨w1, h1, h2⟩ := ih
      obtain ⟨w2, h3, h4⟩ := rung x y o w.first m
      refine ⟨w2 ++ w1, h3.append h1, ?_⟩
      have h5 := h4.right w1
      rw [List.append_assoc] at h5
      exact h5.trans (.cons (A := A.on S) w.first m h2)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := h.some
    exact ⟨t, sub t ht⟩
  · intro x y hx hy
    obtain ⟨a, w⟩ := h.joined (into x hx) (into y hy)
    obtain ⟨b, k, _⟩ := (way y hy).reverse
    exact ⟨_, (way x hx).append ((w.mono sub).append k)⟩
  · intro x y a b k l
    obtain ⟨w1, h1, h2⟩ := project k
    obtain ⟨w2, h3, h4⟩ := project l
    have mid := Deform.left (way x k.first) ((h.flat h1 h3).mono sub)
    exact Deform.cancel (way y k.last) k l (h2.symm.trans (mid.trans h4))

end Simples

/-! ### Readings -/

open Classical in
/-- What a walk shows. Moves that do not change the reading are left out. -/
noncomputable def seen (r : X → Y) : X → List X → List Y
  | _, [] => []
  | x, y :: a => if r y = r x then seen r y a else r y :: seen r y a

/-- The table `A` plays the table `B` through the reading `r`.

* `fit`, `fill`: the legal poses show the legal poses and no others.
* `play`: every walk shows a walk.
* `lift`: every walk of `B` can be played between any two poses over its ends, without any extra
  visible move. In particular silent moves join any two poses with the same reading.
* `loops`: two walks with the same ends are of the same kind exactly when the walks that they show
  are of the same kind. -/
structure Same (A : Table X) (B : Table Y) (r : X → Y) : Prop where
  fit : ∀ {x}, A.ok x → B.ok (r x)
  fill : ∀ y, B.ok y → ∃ x, A.ok x ∧ r x = y
  play : ∀ {x a y}, Walk A x a y → Walk B (r x) (seen r x a) (r y)
  lift : ∀ {x y w}, A.ok x → A.ok y → Walk B (r x) w (r y) → ∃ a, Walk A x a y ∧ seen r x a = w
  loops : ∀ {x y a b}, Walk A x a y → Walk A x b y →
    (Deform A x a b ↔ Deform B (r x) (seen r x a) (seen r x b))

section Seen

variable {r : X → Y} {x y : X}

theorem seen_same (h : r y = r x) (a : List X) : seen r x (y :: a) = seen r y a := by
  simp only [seen, if_pos h]

theorem seen_new (h : r y ≠ r x) (a : List X) : seen r x (y :: a) = r y :: seen r y a := by
  simp only [seen, if_neg h]

theorem seen_comp (r : X → Y) (s : Y → Z) : ∀ (a : List X) (x : X),
    seen (fun x => s (r x)) x a = seen s (r x) (seen r x a)
  | [], _ => rfl
  | y :: a, x => by
    have ih := seen_comp r s a y
    by_cases h : r y = r x
    · have k : (fun x => s (r x)) y = (fun x => s (r x)) x := congrArg s h
      rw [seen_same (r := fun x => s (r x)) k, seen_same (r := r) h, ih, h]
    · rw [seen_new (r := r) h]
      by_cases k : s (r y) = s (r x)
      · rw [seen_same (r := fun x => s (r x)) k, ih]
        exact (seen_same (r := s) k _).symm
      · rw [seen_new (r := fun x => s (r x)) k, ih]
        exact (seen_new (r := s) k _).symm

/-- **Stacking.** A stand-in for a stand-in is a stand-in. -/
theorem Same.comp {A : Table X} {B : Table Y} {C : Table Z} {s : Y → Z} (P : Same A B r)
    (Q : Same B C s) : Same A C (fun x => s (r x)) where
  fit h := Q.fit (P.fit h)
  fill z h := by
    obtain ⟨y, hy, e⟩ := Q.fill z h
    obtain ⟨x, hx, e'⟩ := P.fill y hy
    exact ⟨x, hx, by show s (r x) = z; rw [e', e]⟩
  play h := by
    rw [seen_comp r s]
    exact Q.play (P.play h)
  lift hx hy w := by
    obtain ⟨b, hb, eb⟩ := Q.lift (P.fit hx) (P.fit hy) w
    obtain ⟨a, ha, ea⟩ := P.lift hx hy hb
    exact ⟨a, ha, by rw [seen_comp r s, ea, eb]⟩
  loops h k := by
    rw [seen_comp r s, seen_comp r s]
    exact (P.loops h k).trans (Q.loops (P.play h) (P.play k))

/-- **The same solutions.** Between two poses there is a play with exactly `k` visible moves
exactly when there is one with `k` moves between their readings. -/
theorem Same.solutions {A : Table X} {B : Table Y} (P : Same A B r) (hx : A.ok x) (hy : A.ok y)
    (k : Nat) : (∃ a, Walk A x a y ∧ (seen r x a).length = k) ↔
      ∃ w, Walk B (r x) w (r y) ∧ w.length = k := by
  constructor
  · intro ⟨a, h, n⟩
    exact ⟨_, P.play h, n⟩
  · intro ⟨w, h, n⟩
    obtain ⟨a, h', q⟩ := P.lift hx hy h
    exact ⟨a, h', by rw [q, n]⟩

end Seen

/-! ### Local conditions -/

/-- The legal poses with the reading `y`. -/
def Over (A : Table X) (r : X → Y) (y : Y) (x : X) : Prop := A.ok x ∧ r x = y

/-- A legal move from a pose over `y` to a pose over `y'`. -/
structure Cross (A : Table X) (r : X → Y) (y y' : Y) (x x' : X) : Prop where
  start : Over A r y x
  stop : Over A r y' x'
  step : A.step x x'

/-- Two crossings that are joined by silent moves on both sides. Both ways round are of the same
kind, and everything happens over `y` and `y'`. -/
def Ladder (A : Table X) (r : X → Y) (y y' : Y) (x x' z z' : X) : Prop :=
  ∃ a b, Walk (A.on (Over A r y)) x a z ∧ Walk (A.on (Over A r y')) x' b z' ∧
    Deform (A.on fun t => A.ok t ∧ (r t = y ∨ r t = y')) x (a ++ [z']) (x' :: b)

/-- Local conditions for a stand-in.

* `down`: every square keeps the reading along two opposite sides or shows a square.
* `fiber`: the poses over one reading are simple.
* `edge`, `ladder`: every move can be made, and any two ways to make it are joined by a ladder.
* `up`: every square can be played as a square. -/
structure Tight (A : Table X) (B : Table Y) (r : X → Y) : Prop where
  fit : ∀ {x}, A.ok x → B.ok (r x)
  move : ∀ {x y}, A.ok x → A.ok y → A.step x y → r y = r x ∨ B.step (r x) (r y)
  down : ∀ {x y z u}, A.ok x → A.ok y → A.ok z → A.ok u → A.square x y z u →
    (r y = r x ∧ r u = r z) ∨ (r z = r y ∧ r u = r x) ∨ B.square (r x) (r y) (r z) (r u)
  fiber : ∀ y, B.ok y → Simple A (Over A r y)
  edge : ∀ {y y'}, B.ok y → B.ok y' → B.step y y' → ∃ x x', Cross A r y y' x x'
  ladder : ∀ {y y' x x' z z'}, B.step y y' → Cross A r y y' x x' → Cross A r y y' z z' →
    Ladder A r y y' x x' z z'
  up : ∀ {x y z u}, B.ok x → B.ok y → B.ok z → B.ok u → B.square x y z u →
    ∃ x' y' z' u', Over A r x x' ∧ Over A r y y' ∧ Over A r z z' ∧ Over A r u u' ∧
      A.square x' y' z' u'

section Ladders

variable {A : Table X} {r : X → Y} {y y' : Y} {x x' z z' t t' : X}

theorem Cross.flip (c : Cross A r y y' x x') : Cross A r y' y x' x := ⟨c.stop, c.start, A.sym c.step⟩

theorem Ladder.refl (c : Cross A r y y' x x') : Ladder A r y y' x x' x x' :=
  ⟨[], [], .stop c.start, .stop c.stop, .refl _ _⟩

theorem Ladder.trans (h : Ladder A r y y' x x' z z') (k : Ladder A r y y' z z' t t') :
    Ladder A r y y' x x' t t' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨c, d, k1, k2, k3⟩ := k
  refine ⟨a ++ c, b ++ d, h1.append k1, h2.append k2, ?_⟩
  have e1 := Deform.left (h1.mono (T := fun t => A.ok t ∧ (r t = y ∨ r t = y'))
    fun _ o => ⟨o.1, .inl o.2⟩) k3
  have e2 := h3.right d
  rw [List.append_assoc] at e2 ⊢
  exact e1.trans e2

theorem Ladder.symm (c : Cross A r y y' x x') (h : Ladder A r y y' x x' z z') :
    Ladder A r y y' z z' x x' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have inl : ∀ x, Over A r y x → A.ok x ∧ (r x = y ∨ r x = y') := fun _ o => ⟨o.1, .inl o.2⟩
  have inr : ∀ x, Over A r y' x → A.ok x ∧ (r x = y ∨ r x = y') := fun _ o => ⟨o.1, .inr o.2⟩
  obtain ⟨a1, p1, _, p3⟩ := h1.reverse
  obtain ⟨b1, q1, q2, _⟩ := h2.reverse
  refine ⟨a1, b1, p1, q1, ?_⟩
  have p3' := p3.mono inl
  have q2' := q2.mono inr
  -- a1 x' ~ a1 x' b b1 ~ a1 a z' b1 ~ z' b1
  have e0 : Walk (A.on fun t => A.ok t ∧ (r t = y ∨ r t = y')) x [x'] x' :=
    .move (inl _ c.start) c.step (.stop (inr _ c.stop))
  have e1 := Deform.left (p1.mono inl) (Deform.left e0 q2')
  have e2 := Deform.left (p1.mono inl) (h3.right b1)
  have e3 := p3'.right (z' :: b1)
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e1 e2 e3 ⊢
  exact e1.symm.trans (e2.symm.trans e3)

/-- The same ladder from the other side. -/
theorem Ladder.flip (c : Cross A r y y' x x') (d : Cross A r y y' z z')
    (h : Ladder A r y y' x x' z z') : Ladder A r y' y x' x z' z := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have inl : ∀ x, Over A r y x → A.ok x ∧ (r x = y' ∨ r x = y) := fun _ o => ⟨o.1, .inr o.2⟩
  have inr : ∀ x, Over A r y' x → A.ok x ∧ (r x = y' ∨ r x = y) := fun _ o => ⟨o.1, .inl o.2⟩
  have h3 := h3.mono (T := fun t => A.ok t ∧ (r t = y' ∨ r t = y)) fun _ o => ⟨o.1, o.2.symm⟩
  refine ⟨b, a, h2, h1, ?_⟩
  -- b z ~ x x' b z ~ x a z' z ~ x a
  have e1 := (Deform.back (A := A.on fun t => A.ok t ∧ (r t = y' ∨ r t = y)) (x := x') (y := x)
    (b ++ [z]) (inl _ c.start) (A.sym c.step)).symm
  have e2 := Deform.cons (A := A.on fun t => A.ok t ∧ (r t = y' ∨ r t = y)) (x := x') (y := x)
    (inl _ c.start) (A.sym c.step) (h3.right [z])
  have e3 := Deform.cons (A := A.on fun t => A.ok t ∧ (r t = y' ∨ r t = y)) (x := x') (y := x)
    (inl _ c.start) (A.sym c.step) (Deform.left (h1.mono inl)
      (Deform.back (A := A.on fun t => A.ok t ∧ (r t = y' ∨ r t = y)) (x := z) (y := z') []
        (inr _ d.stop) d.step))
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at e1 e2 e3 ⊢
  exact e1.trans (e2.symm.trans e3)

/-- Let `f` cross from every pose of `K`, and let every move in `K` give a square with the moves of
`f`. Then a walk in `K` gives a ladder. -/
theorem ladder_of_walk {K : X → Prop} (f : X → X) (cross : ∀ x, K x → Cross A r y y' x (f x))
    (rung : ∀ x z, K x → K z → A.step x z → A.square x (f x) (f z) z) {a : List X}
    (w : Walk (A.on K) x a z) : Ladder A r y y' x (f x) z (f z) := by
  induction w with
  | stop o => exact .refl (cross _ o)
  | @move x t z a o m w ih =>
    have o : K x := o
    have o' : K t := w.first
    have q := rung x t o o' m
    refine Ladder.trans ⟨[t], [f t], .move (cross x o).start m (.stop (cross t o').start),
      .move (cross x o).stop (A.sides q).2.1 (.stop (cross t o').stop), ?_⟩ ih
    exact (Deform.square (A := A.on fun t => A.ok t ∧ (r t = y ∨ r t = y')) [] q
      ⟨(cross x o).stop.1, .inr (cross x o).stop.2⟩ ⟨(cross t o').stop.1, .inr (cross t o').stop.2⟩
      ⟨(cross t o').start.1, .inl (cross t o').start.2⟩).symm

end Ladders

/-! ### Tight readings keep plays and kinds of plays -/

section Main

variable {A : Table X} {B : Table Y} {r : X → Y}

theorem Over.ok {y : Y} : ∀ x, Over A r y x → A.ok x := fun _ o => o.1

/-- A walk that shows nothing stays over one reading. -/
theorem quiet {x y : X} {a : List X} (w : Walk A x a y) :
    seen r x a = [] → Walk (A.on (Over A r (r x))) x a y := by
  induction w with
  | stop o => exact fun _ => .stop ⟨o, rfl⟩
  | @move x y z a o m _ ih =>
    intro e
    by_cases h : r y = r x
    · rw [seen_same h] at e
      have k := ih e
      rw [h] at k
      exact .move ⟨o, rfl⟩ m k
    · rw [seen_new h] at e
      exact absurd e (List.cons_ne_nil _ _)

/-- Silent moves show nothing. -/
theorem seen_silent {y : Y} {x x' : X} {a : List X} (w : Walk (A.on (Over A r y)) x a x')
    (b : List X) : seen r x (a ++ b) = seen r x' b := by
  induction w with
  | stop _ => rfl
  | @move x t z a o _ w ih =>
    have o : Over A r y x := o
    have e : r t = r x := (w.first : Over A r y t).2.trans o.2.symm
    rw [List.cons_append, seen_same e, ih]

/-- Cut a walk at its first visible move. -/
theorem crossing {x y : X} {a : List X} (w : Walk A x a y) : ∀ {t v}, seen r x a = t :: v →
    ∃ c g g' b, a = c ++ g' :: b ∧ Walk (A.on (Over A r (r x))) x c g ∧ Cross A r (r x) t g g' ∧
      r g' ≠ r g ∧ Walk A g' b y ∧ seen r g' b = v := by
  induction w with
  | stop _ => intro t v e; exact absurd e (List.cons_ne_nil _ _).symm
  | @move x y z a o m w ih =>
    intro t v e
    by_cases h : r y = r x
    · rw [seen_same h] at e
      obtain ⟨c, g, g', b, k1, k2, k3, k4, k5, k6⟩ := ih e
      rw [h] at k2 k3
      exact ⟨y :: c, g, g', b, by rw [k1]; rfl, .move ⟨o, rfl⟩ m k2, k3, k4, k5, k6⟩
    · rw [seen_new h] at e
      injection e with e1 e2
      exact ⟨[], x, y, a, rfl, .stop ⟨o, rfl⟩, ⟨⟨o, rfl⟩, ⟨w.first, e1⟩, m⟩, h, w, e2⟩

theorem Walk.ambient {S : X → Prop} (sub : ∀ x, S x → A.ok x) {x y : X} {a : List X}
    (w : Walk (A.on S) x a y) : Walk A x a y := w.mono (T := A.ok) sub

theorem Deform.ambient {S : X → Prop} (sub : ∀ x, S x → A.ok x) {x : X} {a b : List X}
    (w : Deform (A.on S) x a b) : Deform A x a b := w.mono (T := A.ok) sub

/-- The place of the first visible move can be changed at will. -/
theorem Tight.recross (T : Tight A B r) {x g g' y : X} {a c : List X} {t : Y} {v : List Y}
    (d : Walk (A.on (Over A r (r x))) x c g) (p : Cross A r (r x) t g g') (k : Walk A x a y)
    (e : seen r x a = t :: v) :
    ∃ b, Walk A g' b y ∧ seen r g' b = v ∧ Deform A x a (c ++ g' :: b) := by
  obtain ⟨c1, h, h', b1, rfl, k1, k2, k3, k4, k5⟩ := crossing k e
  have st : B.step (r x) t := by
    have := (T.move k2.start.1 k2.stop.1 k2.step).resolve_left k3
    rw [k2.start.2, k2.stop.2] at this
    exact this
  obtain ⟨u, v1, l1, l2, l3⟩ := T.ladder st p k2
  refine ⟨v1 ++ b1, (l2.ambient Over.ok).append k4, (seen_silent l2 b1).trans k5, ?_⟩
  have e1 := ((T.fiber _ (T.fit k.first)).flat k1 (d.append l1)).ambient Over.ok |>.right (h' :: b1)
  have e2 := Deform.left (d.ambient Over.ok) ((l3.ambient (A := A) fun _ o => o.1).right b1)
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e1 e2 ⊢
  exact e1.trans e2

/-- Two walks with the same ends that show the same are of the same kind. -/
theorem Tight.alike (T : Tight A B r) : ∀ (v : List Y) {x y : X} {a b : List X}, Walk A x a y →
    Walk A x b y → seen r x a = v → seen r x b = v → Deform A x a b
  | [], x, y, a, b, k, l, e, f =>
    ((T.fiber _ (T.fit k.first)).flat (quiet k e) (quiet l f)).ambient Over.ok
  | t :: v, x, y, a, b, k, l, e, f => by
    obtain ⟨c, g, g', a', rfl, k1, k2, _, k4, k5⟩ := crossing k e
    obtain ⟨b', l1, l2, l3⟩ := T.recross k1 k2 l f
    exact (Deform.left (k1.ambient Over.ok)
      (.cons k2.stop.1 k2.step (T.alike v k4 l1 k5 l2))).trans l3.symm

/-- Every walk can be played between any two poses over its ends. -/
theorem Tight.lifts (T : Tight A B r) {y y' : Y} {v : List Y} (k : Walk B y v y') :
    ∀ {x x'}, Over A r y x → Over A r y' x' → ∃ a, Walk A x a x' ∧ seen r x a = v := by
  induction k with
  | @stop y o =>
    intro x x' h h'
    obtain ⟨a, w⟩ := (T.fiber y o).joined h h'
    have s := seen_silent w []
    rw [List.append_nil] at s
    exact ⟨a, w.ambient Over.ok, s⟩
  | @move y t y' v o m k ih =>
    intro x x' h h'
    obtain ⟨g, g', p⟩ := T.edge o k.first m
    obtain ⟨c, w⟩ := (T.fiber y o).joined h p.start
    obtain ⟨b, k1, k2⟩ := ih p.stop h'
    refine ⟨c ++ g' :: b, (w.ambient Over.ok).append (.move p.start.1 p.step k1), ?_⟩
    have ne : r g' ≠ r g := by
      rw [p.start.2, p.stop.2]
      exact fun e => B.irr (e ▸ m)
    rw [seen_silent w, seen_new ne, k2, p.stop.2]

/-- Walks show walks. -/
theorem Tight.shows (T : Tight A B r) {x y : X} {a : List X} (w : Walk A x a y) :
    Walk B (r x) (seen r x a) (r y) := by
  induction w with
  | stop o => exact .stop (T.fit o)
  | @move x y z a o m w ih =>
    by_cases h : r y = r x
    · rw [seen_same h, ← h]; exact ih
    · rw [seen_new h]; exact .move (T.fit o) ((T.move o w.first m).resolve_left h) ih

/-- Walks of the same kind show walks of the same kind. -/
theorem Tight.shows_kind (T : Tight A B r) {x : X} {a b : List X} (d : Deform A x a b) :
    A.ok x → Deform B (r x) (seen r x a) (seen r x b) := by
  induction d with
  | refl _ _ => exact fun _ => .refl _ _
  | symm _ ih => exact fun o => (ih o).symm
  | trans _ _ ih1 ih2 => exact fun o => (ih1 o).trans (ih2 o)
  | @cons x y a b o m _ ih =>
    intro ox
    by_cases h : r y = r x
    · rw [seen_same h, seen_same h, ← h]; exact ih o
    · rw [seen_new h, seen_new h]
      exact .cons (T.fit o) ((T.move ox o m).resolve_left h) (ih o)
  | @back x y a o m =>
    intro ox
    by_cases h : r y = r x
    · rw [seen_same h, seen_same h.symm]; exact .refl _ _
    · rw [seen_new h, seen_new (Ne.symm h)]
      exact .back _ (T.fit o) ((T.move ox o m).resolve_left h)
  | @square x y z u a q oy oz ou =>
    intro ox
    rcases T.down ox oy oz ou q with ⟨e1, e2⟩ | ⟨e1, e2⟩ | q'
    · -- the first move and the last move of the two ways are silent
      rw [seen_same e1]
      by_cases h : r z = r y
      · have h' : r u = r x := by rw [e2, h, e1]
        rw [seen_same h, seen_same h', seen_same e2.symm]
        exact .refl _ _
      · have h' : r u ≠ r x := by rw [e2, ← e1]; exact h
        rw [seen_new h, seen_new h', seen_same e2.symm, e2]
        exact .refl _ _
    · rw [seen_same e2]
      by_cases h : r y = r x
      · have h' : r z = r u := by rw [e1, h, e2]
        rw [seen_same h, seen_same e1, seen_same h']
        exact .refl _ _
      · have h' : r z ≠ r u := by rw [e1, e2]; exact h
        rw [seen_new h, seen_same e1, seen_new h', e1]
        exact .refl _ _
    · obtain ⟨m1, m2, m3, m4⟩ := B.sides q'
      have n1 : r y ≠ r x := fun e => B.irr (by rw [e] at m1; exact m1)
      have n2 : r z ≠ r y := fun e => B.irr (by rw [e] at m2; exact m2)
      have n3 : r u ≠ r x := fun e => B.irr (by rw [e] at m3; exact m3)
      have n4 : r z ≠ r u := fun e => B.irr (by rw [e] at m4; exact m4)
      rw [seen_new n1, seen_new n2, seen_new n3, seen_new n4]
      exact .square _ q' (T.fit oy) (T.fit oz) (T.fit ou)

/-- Walks that show walks of the same kind are of the same kind. -/
theorem Tight.lifts_kind (T : Tight A B r) {y : Y} {v v' : List Y} (d : Deform B y v v') :
    ∀ {x x' a b}, r x = y → Walk A x a x' → Walk A x b x' → seen r x a = v → seen r x b = v' →
      Deform A x a b := by
  induction d with
  | refl y v => intro x x' a b _ k l e f; exact T.alike v k l e f
  | symm _ ih => intro x x' a b h k l e f; exact (ih h l k f e).symm
  | @trans y v1 v2 v3 d1 _ ih1 ih2 =>
    intro x x' a b h k l e f
    have walk : Walk B y v2 (r x') := (d1.walk _).1 (h ▸ e ▸ T.shows k)
    obtain ⟨c, q1, q2⟩ := T.lifts walk ⟨k.first, h⟩ ⟨k.last, rfl⟩
    exact (ih1 h k q1 e q2).trans (ih2 h q1 l q2 f)
  | @cons y t v v' _ _ _ ih =>
    intro x x' a b h k l e f
    subst h
    obtain ⟨c, g, g', a', rfl, k1, k2, _, k4, k5⟩ := crossing k e
    obtain ⟨b', l1, l2, l3⟩ := T.recross k1 k2 l f
    exact (Deform.left (k1.ambient Over.ok)
      (.cons k2.stop.1 k2.step (ih k2.stop.2 k4 l1 k5 l2))).trans l3.symm
  | @back y t v ot m =>
    intro x x' a b h k l e f
    subst h
    have ox := T.fit k.first
    obtain ⟨g, g', p⟩ := T.edge ox ot m
    obtain ⟨c, q⟩ := (T.fiber _ ox).joined ⟨k.first, rfl⟩ p.start
    obtain ⟨a1, k1, k2, k3⟩ := T.recross q p k e
    have back : Cross A r (r g') (r x) g' g :=
      ⟨⟨p.stop.1, rfl⟩, p.start, A.sym p.step⟩
    obtain ⟨a2, l1, l2, l3⟩ := T.recross (.stop ⟨p.stop.1, rfl⟩) back k1 k2
    have h1 : Deform A x a (c ++ a2) :=
      k3.trans (Deform.left (q.ambient Over.ok)
        ((Deform.cons p.stop.1 p.step l3).trans (.back a2 p.stop.1 p.step)))
    exact h1.trans (T.alike v ((q.ambient Over.ok).append l1) l ((seen_silent q a2).trans l2) f)
  | @square y t z u v q ot oz ou =>
    intro x x' a b h k l e f
    subst h
    have ox := T.fit k.first
    obtain ⟨p1, p2, p3, p4, h1, h2, h3, h4, q'⟩ := T.up ox ot oz ou q
    obtain ⟨m1, m2, m3, m4⟩ := A.sides q'
    obtain ⟨c, w⟩ := (T.fiber _ ox).joined ⟨k.first, rfl⟩ h1
    obtain ⟨a1, k1, k2, k3⟩ := T.recross w ⟨h1, h2, m1⟩ k e
    obtain ⟨a2, l1, l2, l3⟩ := T.recross (.stop ⟨h2.1, rfl⟩)
      (⟨⟨h2.1, rfl⟩, h3, m2⟩ : Cross A r (r p2) z p2 p3) k1 k2
    have d1 : Deform A x a (c ++ p4 :: p3 :: a2) :=
      k3.trans (Deform.left (w.ambient Over.ok)
        ((Deform.cons h2.1 m1 l3).trans (.square a2 q' h2.1 h3.1 h4.1)))
    have way : Walk A p1 (p4 :: p3 :: a2) x' := .move h1.1 m3 (.move h4.1 m4 l1)
    refine d1.trans (T.alike _ ((w.ambient Over.ok).append way) l
      ((seen_silent w _).trans ?_) f)
    obtain ⟨_, _, n3, n4⟩ := B.sides q
    rw [seen_new (r := r), seen_new (r := r), l2, h3.2, h4.2]
    · rw [h3.2, h4.2]; exact fun e => B.irr (by rw [e] at n4; exact n4)
    · rw [h1.2, h4.2]; exact fun e => B.irr (by rw [e] at n3; exact n3)

/-- **Local conditions suffice.** -/
theorem Tight.same (T : Tight A B r) : Same A B r where
  fit := T.fit
  fill y o := (T.fiber y o).some
  play := T.shows
  lift h h' w := T.lifts w ⟨h, rfl⟩ ⟨h', rfl⟩
  loops h k := ⟨fun d => T.shows_kind d h.first, fun d => T.lifts_kind d rfl h k rfl rfl⟩

end Main

/-! ### Surroundings

`Couple M R free` puts the tables `M` and `R` side by side. The condition `free` says which poses
of the two fit together. Every move is a move of one side. -/

inductive CoupleStep (M : Table X) (R : Table Z) : X × Z → X × Z → Prop
  | left {x y} (c) : M.step x y → CoupleStep M R (x, c) (y, c)
  | right (x) {a b} : R.step a b → CoupleStep M R (x, a) (x, b)

inductive CoupleSquare (M : Table X) (R : Table Z) : X × Z → X × Z → X × Z → X × Z → Prop
  | left {x y z u} (c) : M.square x y z u → CoupleSquare M R (x, c) (y, c) (z, c) (u, c)
  | right (x) {a b c d} : R.square a b c d → CoupleSquare M R (x, a) (x, b) (x, c) (x, d)
  | mix {x y a b} : M.step x y → R.step a b → CoupleSquare M R (x, a) (y, a) (y, b) (x, b)
  | xim {x y a b} : M.step x y → R.step a b → CoupleSquare M R (x, a) (x, b) (y, b) (y, a)

def Couple (M : Table X) (R : Table Z) (free : X → Z → Prop) : Table (X × Z) where
  ok p := M.ok p.1 ∧ R.ok p.2 ∧ free p.1 p.2
  step := CoupleStep M R
  square := CoupleSquare M R
  sym h := by
    cases h with
    | left c m => exact .left c (M.sym m)
    | right x m => exact .right x (R.sym m)
  irr {x} h := by
    obtain ⟨x, z⟩ := x
    cases h with
    | left _ m => exact M.irr m
    | right _ m => exact R.irr m
  sides h := by
    cases h with
    | left c q =>
      obtain ⟨m1, m2, m3, m4⟩ := M.sides q
      exact ⟨.left c m1, .left c m2, .left c m3, .left c m4⟩
    | right x q =>
      obtain ⟨m1, m2, m3, m4⟩ := R.sides q
      exact ⟨.right x m1, .right x m2, .right x m3, .right x m4⟩
    | mix m n => exact ⟨.left _ m, .right _ n, .right _ n, .left _ m⟩
    | xim m n => exact ⟨.right _ n, .left _ m, .left _ m, .right _ n⟩

section Couples

variable {M : Table X} {N : Table Y} {R : Table Z} {S : X → Prop} {S' : X × Z → Prop}
  {free : X → Z → Prop} {x y : X} {z : Z} {a b : List X}

theorem Walk.attach (h : ∀ x, S x → S' (x, z)) (w : Walk (M.on S) x a y) :
    Walk ((Couple M R free).on S') (x, z) (a.map fun x => (x, z)) (y, z) := by
  induction w with
  | stop o => exact .stop (h _ o)
  | move o m _ ih => exact .move (h _ o) (CoupleStep.left z m) ih

theorem Deform.attach (h : ∀ x, S x → S' (x, z)) (d : Deform (M.on S) x a b) :
    Deform ((Couple M R free).on S') (x, z) (a.map fun x => (x, z)) (b.map fun x => (x, z)) := by
  induction d with
  | refl _ _ => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons o m _ ih => exact .cons (h _ o) (CoupleStep.left z m) ih
  | back _ o m => exact .back _ (h _ o) (CoupleStep.left z m)
  | square _ q oy oz ou => exact .square _ (CoupleSquare.left z q) (h _ oy) (h _ oz) (h _ ou)

/-- While the surroundings rest, a walk is a walk of the one side. -/
theorem Walk.detach (h : ∀ p, S' p → S p.1 ∧ p.2 = z) {p q : X × Z} {c : List (X × Z)}
    (w : Walk ((Couple M R free).on S') p c q) :
    ∃ a, c = a.map (fun x => (x, z)) ∧ Walk (M.on S) p.1 a q.1 := by
  induction w with
  | stop o => exact ⟨[], rfl, .stop (h _ o).1⟩
  | @move p q r c o m w ih =>
    have o : S' p := o
    have o' : S' q := w.first
    obtain ⟨a, e, k⟩ := ih
    obtain ⟨p, d⟩ := p
    obtain ⟨q, d'⟩ := q
    have e1 : d = z := (h _ o).2
    have e2 : d' = z := (h _ o').2
    subst e1
    subst e2
    have m : CoupleStep M R (p, _) (q, _) := m
    cases m with
    | left _ m => exact ⟨q :: a, by rw [e]; rfl, .move (h _ o).1 m k⟩
    | right _ m => exact absurd m R.irr

theorem Simple.attach (h : Simple M S) (to : ∀ x, S x → S' (x, z))
    (back : ∀ p, S' p → S p.1 ∧ p.2 = z) : Simple (Couple M R free) S' := by
  have shape : ∀ p, S' p → p = (p.1, z) := fun p o => Prod.ext rfl (back p o).2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.some
    exact ⟨_, to x hx⟩
  · intro p q hp hq
    obtain ⟨a, w⟩ := h.joined (back p hp).1 (back q hq).1
    rw [shape p hp, shape q hq]
    exact ⟨_, w.attach to⟩
  · intro p q c d w v
    have hp : S' p := w.first
    obtain ⟨a, e, w'⟩ := w.detach back
    obtain ⟨b, e', v'⟩ := v.detach back
    rw [shape p hp, e, e']
    exact (h.flat w' v').attach to

theorem CoupleStep.only_left {y y' : Y} (m : CoupleStep N R (y, z) (y', z)) : N.step y y' := by
  cases m with
  | left _ m => exact m
  | right _ m => exact absurd m R.irr

theorem CoupleStep.cases {y y' : Y} {z z' : Z} (m : CoupleStep N R (y, z) (y', z')) :
    (N.step y y' ∧ z' = z) ∨ (y' = y ∧ R.step z z') := by
  cases m with
  | left _ m => exact .inl ⟨m, rfl⟩
  | right _ m => exact .inr ⟨rfl, m⟩

/-- A pose over `y` fits wherever `y` fits. -/
theorem Over.attach {s : X → Y} {free : Y → Z → Prop} {y : Y} (h : Over M s y x)
    (o : (Couple N R free).ok (y, z)) :
    Over (Couple M R fun x z => free (s x) z) (fun p => (s p.1, p.2)) (y, z) (x, z) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨⟨h1, o.2⟩, rfl⟩

/-- **Surroundings do not matter.** Let `M` read `N` tightly. Add the same surroundings to both
sides, and let the condition between a pose of `M` and its surroundings depend only on the
reading. Then the reading is still tight. -/
theorem Tight.couple {s : X → Y} (T : Tight M N s) (R : Table Z) (free : Y → Z → Prop) :
    Tight (Couple M R fun x z => free (s x) z) (Couple N R free) fun p => (s p.1, p.2) where
  fit o := ⟨T.fit o.1, o.2⟩
  move o o' m := by
    cases m with
    | left c m =>
      rcases T.move o.1 o'.1 m with e | k
      · exact .inl (Prod.ext e rfl)
      · exact .inr (.left c k)
    | right x m => exact .inr (.right _ m)
  down ox oy oz ou q := by
    cases q with
    | left c q =>
      rcases T.down ox.1 oy.1 oz.1 ou.1 q with ⟨e1, e2⟩ | ⟨e1, e2⟩ | k
      · exact .inl ⟨Prod.ext e1 rfl, Prod.ext e2 rfl⟩
      · exact .inr (.inl ⟨Prod.ext e1 rfl, Prod.ext e2 rfl⟩)
      · exact .inr (.inr (.left c k))
    | right x q => exact .inr (.inr (.right _ q))
    | mix m n =>
      rcases T.move ox.1 oy.1 m with e | k
      · exact .inl ⟨Prod.ext e rfl, Prod.ext e.symm rfl⟩
      · exact .inr (.inr (.mix k n))
    | xim m n =>
      rcases T.move ox.1 oz.1 m with e | k
      · exact .inr (.inl ⟨Prod.ext e rfl, Prod.ext e rfl⟩)
      · exact .inr (.inr (.xim k n))
  fiber := fun (c, z) o => (T.fiber c o.1).attach (z := z)
    (fun _ h => h.attach o)
    (fun _ h => ⟨⟨h.1.1, congrArg Prod.fst h.2⟩, congrArg Prod.snd h.2⟩)
  edge o o' m := by
    cases m with
    | left c m =>
      obtain ⟨x, x', p⟩ := T.edge o.1 o'.1 m
      exact ⟨_, _, p.start.attach o, p.stop.attach o', .left c p.step⟩
    | right y m =>
      obtain ⟨x, h⟩ := (T.fiber y o.1).some
      exact ⟨_, _, h.attach o, h.attach o', .right x m⟩
  ladder {y y' p p' q q'} m c d := by
    obtain ⟨⟨o1, e1⟩, ⟨o2, e2⟩, m1⟩ := c
    obtain ⟨⟨o3, e3⟩, ⟨o4, e4⟩, m2⟩ := d
    cases m1 with
    | @left x x' c k =>
      cases m2 with
      | @left t t' c' l =>
        obtain rfl : c' = c := congrArg Prod.snd (e3.trans e1.symm)
        obtain rfl : (s x, c') = y := e1
        obtain rfl : (s x', c') = y' := e2
        have k' : N.step (s x) (s x') := CoupleStep.only_left m
        obtain ⟨a, b, h1, h2, h3⟩ := T.ladder k' ⟨⟨o1.1, rfl⟩, ⟨o2.1, rfl⟩, k⟩
          ⟨⟨o3.1, congrArg Prod.fst e3⟩, ⟨o4.1, congrArg Prod.fst e4⟩, l⟩
        have f1 : (Couple N R free).ok (s x, c') := ⟨T.fit o1.1, o1.2⟩
        have f2 : (Couple N R free).ok (s x', c') := ⟨T.fit o2.1, o2.2⟩
        refine ⟨_, _, h1.attach fun _ h => h.attach f1, h2.attach fun _ h => h.attach f2, ?_⟩
        have := h3.attach (M := M) (R := R) (free := fun x z => free (s x) z) (z := c')
          (S' := fun t => (Couple M R fun x z => free (s x) z).ok t ∧
            ((s t.1, t.2) = (s x, c') ∨ (s t.1, t.2) = (s x', c'))) (by
            intro t h
            rcases h.2 with e | e
            · exact ⟨(Over.attach ⟨h.1, e⟩ f1).1, .inl (Prod.ext e rfl)⟩
            · exact ⟨(Over.attach ⟨h.1, e⟩ f2).1, .inr (Prod.ext e rfl)⟩)
        simpa only [List.map_append, List.map_cons, List.map_nil] using this
      | @right t a b l =>
        have h1 : s t = y.1 := congrArg Prod.fst e3
        have h2 : s t = y'.1 := congrArg Prod.fst e4
        have h3 : c = y.2 := congrArg Prod.snd e1
        have h4 : c = y'.2 := congrArg Prod.snd e2
        have : y = y' := Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)
        exact absurd (this ▸ m) (Couple N R free).irr
    | @right x a b k =>
      cases m2 with
      | @left t t' c' l =>
        have h1 : s x = y.1 := congrArg Prod.fst e1
        have h2 : s x = y'.1 := congrArg Prod.fst e2
        have h3 : c' = y.2 := congrArg Prod.snd e3
        have h4 : c' = y'.2 := congrArg Prod.snd e4
        have : y = y' := Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)
        exact absurd (this ▸ m) (Couple N R free).irr
      | @right t a' b' l =>
        obtain rfl : a' = a := congrArg Prod.snd (e3.trans e1.symm)
        obtain rfl : b' = b := congrArg Prod.snd (e4.trans e2.symm)
        obtain rfl : (s x, a') = y := e1
        obtain rfl : (s x, b') = y' := e2
        have h3 : s t = s x := congrArg Prod.fst e3
        have f1 : (Couple N R free).ok (s x, a') := ⟨T.fit o1.1, o1.2⟩
        have f2 : (Couple N R free).ok (s x, b') := ⟨T.fit o2.1, o2.2⟩
        obtain ⟨c, w⟩ := (T.fiber _ (T.fit o1.1)).joined ⟨o1.1, rfl⟩ ⟨o3.1, h3⟩
        have w := w.attach (R := R) (free := fun x z => free (s x) z) (z := a')
          (S' := fun p => Over M s (s x) p.1 ∧ p.2 = a') fun _ h => ⟨h, rfl⟩
        refine ladder_of_walk (fun p => (p.1, b')) ?_ ?_ w
        · rintro ⟨p, q⟩ ⟨h, e⟩
          obtain rfl : q = a' := e
          exact ⟨h.attach f1, h.attach f2, .right p k⟩
        · rintro ⟨p, q⟩ ⟨p', q'⟩ ⟨_, e⟩ ⟨_, e'⟩ n
          obtain rfl : q = a' := e
          obtain rfl : q' = q := e'
          exact .xim (CoupleStep.only_left n) k
  up {y1 y2 y3 y4} o1 o2 o3 o4 q := by
    cases q with
    | left c q =>
      obtain ⟨p1, p2, p3, p4, h1, h2, h3, h4, k⟩ := T.up o1.1 o2.1 o3.1 o4.1 q
      exact ⟨_, _, _, _, h1.attach o1, h2.attach o2, h3.attach o3, h4.attach o4, .left c k⟩
    | right y q =>
      obtain ⟨x, h⟩ := (T.fiber y o1.1).some
      exact ⟨_, _, _, _, h.attach o1, h.attach o2, h.attach o3, h.attach o4, .right x q⟩
    | mix m n =>
      obtain ⟨x, x', p⟩ := T.edge o1.1 o2.1 m
      exact ⟨_, _, _, _, p.start.attach o1, p.stop.attach o2, p.stop.attach o3,
        p.start.attach o4,
        .mix p.step n⟩
    | xim m n =>
      obtain ⟨x, x', p⟩ := T.edge o1.1 o3.1 m
      exact ⟨_, _, _, _, p.start.attach o1, p.start.attach o2, p.stop.attach o3,
        p.stop.attach o4,
        .xim p.step n⟩

end Couples

/-! ### Parts on graphs -/

/-- A graph without loops and parallel edges. Every edge has a tail and a head. -/
structure Graph (V : Type) where
  E : Type
  tail : E → V
  head : E → V
  proper : ∀ e, tail e ≠ head e
  single : ∀ e f, (tail e = tail f ∧ head e = head f) ∨ (tail e = head f ∧ head e = tail f) → e = f

namespace Graph

variable {V : Type} (G : Graph V)

/-- Two vertices are joined by an edge. -/
def near (u v : V) : Prop :=
  ∃ e, (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

theorem near_symm {u v : V} : G.near u v → G.near v u := fun ⟨e, h⟩ => ⟨e, h.symm⟩

theorem near_irr {v : V} : ¬ G.near v v := fun ⟨e, h⟩ => by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> exact G.proper e (a.trans b.symm)

/-- One part that moves along the edges, with nothing around it. -/
def track : Table V where
  ok _ := True
  step := G.near
  square _ _ _ _ := False
  sym := G.near_symm
  irr := G.near_irr
  sides h := h.elim

/-- The cells of a graph are its vertices and its edges. These are the ends of a cell. -/
def ends : V ⊕ G.E → V → Prop
  | .inl v, u => u = v
  | .inr e, u => u = G.tail e ∨ u = G.head e

theorem ends_self (e : G.E) : G.ends (.inr e) (G.tail e) ∧ G.ends (.inr e) (G.head e) :=
  ⟨.inl rfl, .inr rfl⟩

/-- A cell is known by its ends. -/
theorem ends_inj {c d : V ⊕ G.E} (h : ∀ v, G.ends c v ↔ G.ends d v) : c = d := by
  cases c with
  | inl u =>
    cases d with
    | inl v => exact congrArg Sum.inl ((h u).1 rfl)
    | inr e => exact absurd (((h _).2 (.inl rfl)).trans ((h _).2 (.inr rfl)).symm) (G.proper e)
  | inr e =>
    cases d with
    | inl v => exact absurd (((h _).1 (.inl rfl)).trans ((h _).1 (.inr rfl)).symm) (G.proper e)
    | inr f =>
      rcases (h (G.tail e)).1 (.inl rfl) with a | a <;> rcases (h (G.head e)).1 (.inr rfl) with b | b
      · exact absurd (a.trans b.symm) (G.proper e)
      · exact congrArg Sum.inr (G.single e f (.inl ⟨a, b⟩))
      · exact congrArg Sum.inr (G.single e f (.inr ⟨a, b⟩))
      · exact absurd (a.trans b.symm) (G.proper e)

/-- The edge `e` has a second end besides `v`. -/
theorem other_end {e : G.E} {v : V} (h : G.ends (.inr e) v) : ∃ w, w ≠ v ∧
    (∀ x, G.ends (.inr e) x ↔ x = v ∨ x = w) ∧ G.near v w := by
  rcases h with rfl | rfl
  · exact ⟨_, Ne.symm (G.proper e), fun _ => Iff.rfl, e, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, G.proper e, fun _ => or_comm, e, .inr ⟨rfl, rfl⟩⟩

/-- Every edge gets a new vertex in its middle. The vertices of the new graph are the cells. -/
def split : Graph (V ⊕ G.E) where
  E := G.E × Bool
  tail p := .inr p.1
  head p := .inl (if p.2 then G.head p.1 else G.tail p.1)
  proper _ := by simp
  single := by
    rintro ⟨e, b⟩ ⟨f, c⟩ (⟨h1, h2⟩ | ⟨h1, _⟩)
    · obtain rfl : e = f := Sum.inr.inj h1
      have h2 := Sum.inl.inj h2
      cases b <;> cases c <;> simp only [if_true, if_false, Bool.false_eq_true] at h2
      · rfl
      · exact absurd h2 (G.proper e)
      · exact absurd h2.symm (G.proper e)
      · rfl
    · cases h1

/-- In the new graph a vertex and an edge are joined when the vertex is an end of the edge. -/
theorem split_near {c d : V ⊕ G.E} : G.split.near c d ↔ ∃ v e, G.ends (.inr e) v ∧
    ((c = .inl v ∧ d = .inr e) ∨ (c = .inr e ∧ d = .inl v)) := by
  constructor
  · rintro ⟨⟨e, b⟩, h⟩
    refine ⟨if b then G.head e else G.tail e, e, ?_, ?_⟩
    · cases b
      · exact .inl rfl
      · exact .inr rfl
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inr ⟨h1.symm, h2.symm⟩
      · exact .inl ⟨h2.symm, h1.symm⟩
  · rintro ⟨v, e, h, k⟩
    have : ∃ b : Bool, (if b then G.head e else G.tail e) = v := by
      rcases h with h | h
      · exact ⟨false, h.symm⟩
      · exact ⟨true, h.symm⟩
    obtain ⟨b, hb⟩ := this
    refine ⟨(e, b), ?_⟩
    rcases k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inr ⟨h2.symm, by rw [h1, ← hb]; rfl⟩
    · exact .inl ⟨h1.symm, by rw [h2, ← hb]; rfl⟩

/-- If `d` has just one more end than `c`, then `c` is a vertex and `d` an edge at it. -/
theorem ends_grow {c d : V ⊕ G.E} {b : V} (hd : G.ends d b) (hc : ¬ G.ends c b)
    (h : ∀ v, v ≠ b → (G.ends c v ↔ G.ends d v)) :
    ∃ v e, c = .inl v ∧ d = .inr e ∧ G.ends (.inr e) v := by
  have key : ∀ v, G.ends c v → v ≠ b ∧ G.ends d v := fun v k =>
    have ne : v ≠ b := fun e => hc (e ▸ k)
    ⟨ne, (h v ne).1 k⟩
  cases c with
  | inl v =>
    obtain ⟨ne, k⟩ := key v rfl
    cases d with
    | inl u => exact absurd (k.trans hd.symm) ne
    | inr e => exact ⟨v, e, rfl, rfl, k⟩
  | inr f =>
    obtain ⟨n1, k1⟩ := key _ (.inl rfl)
    obtain ⟨n2, k2⟩ := key _ (.inr rfl)
    cases d with
    | inl u => exact absurd (k1.trans hd.symm) n1
    | inr e =>
      obtain ⟨w, _, k, _⟩ := G.other_end hd
      have a := ((k _).1 k1).resolve_left n1
      have b := ((k _).1 k2).resolve_left n2
      exact absurd (a.trans b.symm) (G.proper f)

/-- An edge is read as its tail. -/
def round : V ⊕ G.E → V
  | .inl v => v
  | .inr e => G.tail e

theorem round_ends (c : V ⊕ G.E) : G.ends c (G.round c) := by
  cases c with
  | inl v => exact rfl
  | inr e => exact .inl rfl

/-- The two halves of an edge. One is silent and the other shows the step. -/
theorem split_step {c d : V ⊕ G.E} (h : G.split.near c d) : G.round d = G.round c ∨
    G.near (G.round c) (G.round d) := by
  obtain ⟨v, e, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := G.split_near.1 h
  · rcases k with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨e, .inr ⟨rfl, rfl⟩⟩
  · rcases k with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨e, .inl ⟨rfl, rfl⟩⟩

/-- The crossing of a step is the half at the head of its edge. -/
theorem split_cross {c d : V ⊕ G.E} (h : G.split.near c d) (ne : G.round c ≠ G.round d) :
    ∃ e, (c = .inr e ∧ d = .inl (G.head e)) ∨ (c = .inl (G.head e) ∧ d = .inr e) := by
  obtain ⟨v, e, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := G.split_near.1 h
  · rcases k with rfl | rfl
    · exact absurd rfl ne
    · exact ⟨e, .inr ⟨rfl, rfl⟩⟩
  · rcases k with rfl | rfl
    · exact absurd rfl ne
    · exact ⟨e, .inl ⟨rfl, rfl⟩⟩

theorem split_exists {u v : V} (h : G.near u v) : ∃ c d, G.split.near c d ∧ G.round c = u ∧
    G.round d = v ∧ (∀ t, G.ends c t → t = u ∨ t = v) ∧ ∀ t, G.ends d t → t = u ∨ t = v := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨.inr e, .inl (G.head e), G.split_near.2 ⟨_, e, .inr rfl, .inr ⟨rfl, rfl⟩⟩, rfl, rfl,
      fun _ h => h, fun _ h => .inr h⟩
  · exact ⟨.inl (G.head e), .inr e, G.split_near.2 ⟨_, e, .inr rfl, .inl ⟨rfl, rfl⟩⟩, rfl, rfl,
      fun _ h => .inl h, fun _ h => h.symm⟩

theorem split_unique {c d c' d' : V ⊕ G.E} (h : G.split.near c d) (h' : G.split.near c' d')
    (e1 : G.round c' = G.round c) (e2 : G.round d' = G.round d) (ne : G.round c ≠ G.round d) :
    c' = c ∧ d' = d := by
  obtain ⟨e, k⟩ := G.split_cross h ne
  obtain ⟨f, k'⟩ := G.split_cross h' (by rw [e1, e2]; exact ne)
  rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := G.single f e (.inl ⟨e1, e2⟩)
    exact ⟨rfl, rfl⟩
  · obtain rfl := G.single f e (.inr ⟨e2, e1⟩)
    exact absurd e1.symm (G.proper f)
  · obtain rfl := G.single f e (.inr ⟨e1, e2⟩)
    exact absurd e1 (G.proper f)
  · obtain rfl := G.single f e (.inl ⟨e2, e1⟩)
    exact ⟨rfl, rfl⟩

end Graph

section Rounding

variable {V : Type} (G : Graph V) (R : Table Z) (free : V → Z → Prop)

/-- The part is on a cell of its graph. A cell fits when all its ends fit. -/
def Cells : Table ((V ⊕ G.E) × Z) :=
  Couple G.split.track R fun c z => ∀ v, G.ends c v → free v z

variable {G R free}

/-- A cell whose ends are among `u` and `v` fits whatever both of them fit. -/
theorem cell_over {c : V ⊕ G.E} {u v w : V} {z : Z} (e : G.round c = w)
    (h : ∀ t, G.ends c t → t = u ∨ t = v) (o : (Couple G.track R free).ok (u, z))
    (o' : (Couple G.track R free).ok (v, z)) :
    Over (Cells G R free) (fun p => (G.round p.1, p.2)) (w, z) (c, z) := by
  refine ⟨⟨trivial, o.2.1, fun t k => ?_⟩, Prod.ext e rfl⟩
  rcases h t k with rfl | rfl
  · exact o.2.2
  · exact o'.2.2

theorem vertex_over {v : V} {z : Z} (o : (Couple G.track R free).ok (v, z)) :
    Over (Cells G R free) (fun p => (G.round p.1, p.2)) (v, z) (.inl v, z) :=
  cell_over rfl (fun _ h => .inl h) o o

/-- The cells that are read as `v` are `v` and the edges with tail `v`. -/
theorem cell_shape {c : V ⊕ G.E} {v : V} (h : G.round c = v) : c = .inl v ∨ G.split.near c (.inl v) := by
  cases c with
  | inl u => exact .inl (congrArg Sum.inl h)
  | inr e => exact .inr (G.split_near.2 ⟨v, e, .inl h.symm, .inr ⟨rfl, rfl⟩⟩)

/-- Every move of the surroundings that is made from an edge can be made from its tail instead. -/
theorem cell_ladder {c : V ⊕ G.E} {v : V} {z z' : Z} (n : R.step z z')
    (h : Over (Cells G R free) (fun p => (G.round p.1, p.2)) (v, z) (c, z))
    (h' : Over (Cells G R free) (fun p => (G.round p.1, p.2)) (v, z') (c, z')) :
    Ladder (Cells G R free) (fun p => (G.round p.1, p.2)) (v, z) (v, z') (c, z) (c, z')
      (.inl v, z) (.inl v, z') := by
  have e : G.round c = v := congrArg Prod.fst h.2
  have o : (Couple G.track R free).ok (v, z) :=
    ⟨trivial, h.1.2.1, e ▸ h.1.2.2 _ (G.round_ends c)⟩
  have o' : (Couple G.track R free).ok (v, z') :=
    ⟨trivial, h'.1.2.1, e ▸ h'.1.2.2 _ (G.round_ends c)⟩
  let K : (V ⊕ G.E) × Z → Prop := fun p => p.2 = z ∧
    Over (Cells G R free) (fun p => (G.round p.1, p.2)) (v, z) p ∧
    Over (Cells G R free) (fun p => (G.round p.1, p.2)) (v, z') (p.1, z')
  have walk : ∃ a, Walk ((Cells G R free).on K) (c, z) a (.inl v, z) := by
    rcases cell_shape e with k | k
    · rw [← k]
      exact ⟨[], .stop ⟨rfl, h, h'⟩⟩
    · exact ⟨_, .move (show K (c, z) from ⟨rfl, h, h'⟩) (CoupleStep.left z k)
        (.stop (show K (.inl v, z) from ⟨rfl, vertex_over o, vertex_over o'⟩))⟩
  obtain ⟨a, w⟩ := walk
  refine ladder_of_walk (fun p => (p.1, z')) ?_ ?_ w
  · rintro ⟨d, _⟩ ⟨rfl, k, k'⟩
    exact ⟨k, k', .right d n⟩
  · rintro ⟨d, _⟩ ⟨d', _⟩ ⟨rfl, _, _⟩ ⟨rfl, _, _⟩ m
    exact .xim (CoupleStep.only_left m) n

variable (G R free)

/-- **A new position in the middle of every edge.** A part on a graph may be replaced by a part
on the cells of the graph. -/
theorem round_tight : Tight (Cells G R free) (Couple G.track R free) fun p => (G.round p.1, p.2) where
  fit {p} o := ⟨trivial, o.2.1, o.2.2 _ (G.round_ends p.1)⟩
  move {p q} _ _ m := by
    change CoupleStep _ _ p q at m
    cases m with
    | left c m =>
      rcases G.split_step m with e | k
      · exact .inl (Prod.ext e rfl)
      · exact .inr (.left c k)
    | right x m => exact .inr (.right _ m)
  down {p q r s} _ _ _ _ m := by
    change CoupleSquare _ _ p q r s at m
    cases m with
    | left c q => exact q.elim
    | right x q => exact .inr (.inr (.right _ q))
    | mix m n =>
      rcases G.split_step m with e | k
      · exact .inl ⟨Prod.ext e rfl, Prod.ext e.symm rfl⟩
      · exact .inr (.inr (.mix k n))
    | xim m n =>
      rcases G.split_step m with e | k
      · exact .inr (.inl ⟨Prod.ext e rfl, Prod.ext e rfl⟩)
      · exact .inr (.inr (.xim k n))
  fiber := fun (v, z) o => by
    refine Simple.push (T := fun p => p = (.inl v, z)) (.point rfl fun _ h => h)
      (fun p h => h ▸ vertex_over o) (fun _ => (.inl v, z)) (fun _ _ => rfl) ?_ ?_
    · rintro ⟨c, z'⟩ h
      obtain rfl : z' = z := congrArg Prod.snd h.2
      rcases cell_shape (congrArg Prod.fst h.2) with k | k
      · exact .inl (Prod.ext k.symm rfl)
      · exact .inr (.left z' k)
    · rintro ⟨c, z'⟩ ⟨d, z''⟩ h h' m
      obtain rfl : z' = z := congrArg Prod.snd h.2
      obtain rfl : z'' = z' := congrArg Prod.snd h'.2
      refine .inl ⟨rfl, ?_⟩
      obtain ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := G.split_near.1 (CoupleStep.only_left m)
      · exact .inl (Prod.ext (congrArg Sum.inl (congrArg Prod.fst h.2).symm) rfl)
      · exact .inr (Prod.ext (congrArg Sum.inl (congrArg Prod.fst h'.2).symm) rfl)
  edge {y y'} o o' m := by
    change CoupleStep _ _ y y' at m
    cases m with
    | left z m =>
      obtain ⟨c, d, k, h, h', k1, k2⟩ := G.split_exists m
      exact ⟨(c, z), (d, z), cell_over h k1 o o', cell_over h' k2 o o', .left z k⟩
    | right v m => exact ⟨_, _, vertex_over o, vertex_over o', .right _ m⟩
  ladder {y y' p p' q q'} m c d := by
    obtain ⟨v, z⟩ := y
    obtain ⟨v', z'⟩ := y'
    obtain ⟨c1, e1⟩ := p
    obtain ⟨c2, e2⟩ := p'
    obtain ⟨c3, e3⟩ := q
    obtain ⟨c4, e4⟩ := q'
    obtain rfl : e1 = z := congrArg Prod.snd c.start.2
    obtain rfl : e2 = z' := congrArg Prod.snd c.stop.2
    obtain rfl : e3 = e1 := congrArg Prod.snd d.start.2
    obtain rfl : e4 = e2 := congrArg Prod.snd d.stop.2
    have h1 : G.round c1 = v := congrArg Prod.fst c.start.2
    have h2 : G.round c2 = v' := congrArg Prod.fst c.stop.2
    have h3 : G.round c3 = v := congrArg Prod.fst d.start.2
    have h4 : G.round c4 = v' := congrArg Prod.fst d.stop.2
    rcases CoupleStep.cases m with ⟨n, rfl⟩ | ⟨rfl, n⟩
    · have ne : v ≠ v' := fun e => G.near_irr (e ▸ n)
      obtain ⟨rfl, rfl⟩ := G.split_unique (CoupleStep.only_left c.step) (CoupleStep.only_left d.step)
        (h3.trans h1.symm) (h4.trans h2.symm) (by rw [h1, h2]; exact ne)
      exact .refl c
    · have same : ∀ {c d : V ⊕ G.E}, (Cells G R free).step (c, e3) (d, e4) → d = c := by
        intro c d k
        rcases CoupleStep.cases k with ⟨_, e⟩ | ⟨e, _⟩
        · exact absurd (e ▸ n) R.irr
        · exact e
      obtain rfl := same c.step
      obtain rfl := same d.step
      exact (cell_ladder n c.start c.stop).trans ((cell_ladder n d.start d.stop).symm d)
  up {y1 y2 y3 y4} o1 o2 o3 o4 q := by
    change CoupleSquare _ _ y1 y2 y3 y4 at q
    cases q with
    | left _ q => exact q.elim
    | right v q =>
      exact ⟨_, _, _, _, vertex_over o1, vertex_over o2, vertex_over o3, vertex_over o4, .right _ q⟩
    | mix m n =>
      obtain ⟨c, d, k, h, h', k1, k2⟩ := G.split_exists m
      exact ⟨_, _, _, _, cell_over h k1 o1 o2, cell_over h' k2 o1 o2, cell_over h' k2 o4 o3,
        cell_over h k1 o4 o3, .mix k n⟩
    | xim m n =>
      obtain ⟨c, d, k, h, h', k1, k2⟩ := G.split_exists m
      exact ⟨_, _, _, _, cell_over h k1 o1 o4, cell_over h k1 o2 o3, cell_over h' k2 o2 o3,
        cell_over h' k2 o1 o4, .xim k n⟩

/-! ### The substitution lemma -/

theorem couple_congr {M : Table X} {free free' : X → Z → Prop}
    (h : ∀ x, M.ok x → ∀ z, free x z ↔ free' x z) : Couple M R free = Couple M R free' := by
  have : (Couple M R free).ok = (Couple M R free').ok := funext fun p => propext
    ⟨fun o => ⟨o.1, o.2.1, (h _ o.1 _).1 o.2.2⟩, fun o => ⟨o.1, o.2.1, (h _ o.1 _).2 o.2.2⟩⟩
  unfold Couple at this ⊢
  simp only [Table.mk.injEq, and_true]
  exact this

/-- **Substitution.** A part moves on the graph `G` in some surroundings `R`, and `free v z` says
that the vertex `v` and the surroundings `z` fit together. Let `M` be a machine that reads the
cells of `G` tightly. Each pose of `M` demands some vertices, and these are exactly the ends of
the cell that it shows. Replace the part by `M` and let every demanded vertex fit the
surroundings. The new machine plays the old one: same plays, same solutions and same kinds. -/
theorem substitution {M : Table X} {s : X → V ⊕ G.E} (T : Tight M G.split.track s)
    (need : X → V → Prop) (demand : ∀ x, M.ok x → ∀ v, need x v ↔ G.ends (s x) v) :
    Same (Couple M R fun x z => ∀ v, need x v → free v z) (Couple G.track R free)
      fun p => (G.round (s p.1), p.2) := by
  rw [couple_congr (R := R) (free' := fun x z => ∀ v, G.ends (s x) v → free v z) fun x o z =>
    ⟨fun h v k => h v ((demand x o v).2 k), fun h v k => h v ((demand x o v).1 k)⟩]
  exact (T.couple R fun c z => ∀ v, G.ends c v → free v z).same.comp (round_tight G R free).same

end Rounding

end Tracks
