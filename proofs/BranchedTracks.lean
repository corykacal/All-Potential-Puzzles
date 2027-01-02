import StandIn
import StraightBars
/-!
**Parts on branched tracks are never needed.**

`straight_bars`: take any machine with finitely many parts, where each part moves on its own finite
graph and every condition concerns one part or two parts. There is a machine of straight bars with
at most four places each, with conditions on one bar or two bars only, and a reading of its poses
by the poses of the old machine, that has the same plays, the same solutions and the same kinds of
plays. It has one bar for every vertex and every edge of the graphs. For a graph without
triangles one bar for every vertex is enough.

`replace_part` replaces a single part by any machine whose vertices can be read from single parts.
-/
namespace Tracks

variable {X Y Z I J C : Type}

/-! ### Machines with conditions on single parts and on pairs of parts -/

/-- Part `i` has the positions `At i`, and one step takes it from `a` to `b` when `near i a b`.
`fits i j a b` allows part `i` at `a` together with part `j` at `b`. The case `i = j` is a
condition on one part. -/
structure Machine (I : Type) where
  At : I → Type
  near : ∀ i, At i → At i → Prop
  fits : ∀ i j, At i → At j → Prop
  sym : ∀ i {a b}, near i a b → near i b a
  irr : ∀ i {a}, ¬ near i a a

/-- Part `i` makes one step and every other part rests. -/
def Machine.Turn (M : Machine I) (i : I) (p q : ∀ i, M.At i) : Prop :=
  M.near i (p i) (q i) ∧ ∀ j, j ≠ i → q j = p j

/-- A pose is legal when all conditions hold. A move is a step of one part between legal poses.
A square consists of steps of two different parts. -/
def Machine.table (M : Machine I) : Table (∀ i, M.At i) where
  ok p := ∀ i j, M.fits i j (p i) (p j)
  step p q := ∃ i, M.Turn i p q
  square p q r s := ∃ i j, i ≠ j ∧ M.Turn i p q ∧ M.Turn j q r ∧ M.Turn j p s ∧ M.Turn i s r
  sym := fun ⟨i, h, k⟩ => ⟨i, M.sym i h, fun j ne => (k j ne).symm⟩
  irr := fun ⟨i, h, _⟩ => M.irr i h
  sides := fun ⟨i, j, _, a, b, c, d⟩ => ⟨⟨i, a⟩, ⟨j, b⟩, ⟨j, c⟩, ⟨i, d⟩⟩

/-- Part `i` is a straight bar with at most four places. Its positions are numbered along a line,
a step goes to a neighbor, and only the places 0 to 3 are allowed. -/
def Machine.Straight (M : Machine I) (i : I) : Prop :=
  ∃ place : M.At i → Nat, (∀ {a b}, place a = place b → a = b) ∧
    (∀ a b, M.near i a b ↔ (place b = place a + 1 ∨ place a = place b + 1)) ∧
    ∀ a, M.fits i i a a → place a ≤ 3

/-! ### Two ways to write the same table -/

/-- A renaming of the poses. -/
theorem Tight.iso {A : Table X} {B : Table Y} {f : X → Y} {g : Y → X} (gf : ∀ x, g (f x) = x)
    (fg : ∀ y, f (g y) = y) (ok : ∀ x, A.ok x ↔ B.ok (f x))
    (step : ∀ x y, A.step x y ↔ B.step (f x) (f y))
    (square : ∀ x y z u, A.square x y z u ↔ B.square (f x) (f y) (f z) (f u)) : Tight A B f where
  fit := (ok _).1
  move _ _ m := .inr ((step _ _).1 m)
  down _ _ _ _ q := .inr (.inr ((square _ _ _ _).1 q))
  fiber y o := .point (t := g y) ⟨(ok _).2 ((fg y).symm ▸ o), fg y⟩
    fun x h => by rw [← h.2, gf]
  edge {y y'} o o' m := ⟨g y, g y', ⟨(ok _).2 ((fg y).symm ▸ o), fg y⟩,
    ⟨(ok _).2 ((fg y').symm ▸ o'), fg y'⟩, (step _ _).2 (by rw [fg, fg]; exact m)⟩
  ladder {y y' x x' z z'} _ c d := by
    have e : ∀ {y x z}, Over A f y x → Over A f y z → z = x := fun {y x z} h k => by
      rw [← gf z, k.2, ← h.2, gf]
    obtain rfl := e c.start d.start
    obtain rfl := e c.stop d.stop
    exact .refl c
  up {x y z u} ox oy oz ou q := ⟨g x, g y, g z, g u, ⟨(ok _).2 ((fg x).symm ▸ ox), fg x⟩,
    ⟨(ok _).2 ((fg y).symm ▸ oy), fg y⟩, ⟨(ok _).2 ((fg z).symm ▸ oz), fg z⟩,
    ⟨(ok _).2 ((fg u).symm ▸ ou), fg u⟩, (square _ _ _ _).2 (by rw [fg, fg, fg, fg]; exact q)⟩

theorem Same.refl (A : Table X) : Same A A fun x => x :=
  (Tight.iso (g := fun x => x) (fun _ => rfl) (fun _ => rfl) (fun _ => Iff.rfl)
    (fun _ _ => Iff.rfl) fun _ _ _ _ => Iff.rfl).same

theorem coupleStep_iff {M : Table X} {R : Table Z} {p q : X × Z} : CoupleStep M R p q ↔
    (M.step p.1 q.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ R.step p.2 q.2) := by
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  constructor
  · intro h
    exact h.cases
  · rintro (⟨m, e⟩ | ⟨e, m⟩)
    · obtain rfl : b = a := e
      exact .left _ m
    · obtain rfl : y = x := e
      exact .right _ m

theorem coupleSquare_iff {M : Table X} {R : Table Z} {p q r s : X × Z} :
    CoupleSquare M R p q r s ↔
    (M.square p.1 q.1 r.1 s.1 ∧ q.2 = p.2 ∧ r.2 = p.2 ∧ s.2 = p.2) ∨
    (R.square p.2 q.2 r.2 s.2 ∧ q.1 = p.1 ∧ r.1 = p.1 ∧ s.1 = p.1) ∨
    (M.step p.1 q.1 ∧ R.step p.2 s.2 ∧ q.2 = p.2 ∧ r.1 = q.1 ∧ r.2 = s.2 ∧ s.1 = p.1) ∨
    (M.step p.1 s.1 ∧ R.step p.2 q.2 ∧ q.1 = p.1 ∧ r.1 = s.1 ∧ r.2 = q.2 ∧ s.2 = p.2) := by
  constructor
  · intro h
    cases h with
    | left c q => exact .inl ⟨q, rfl, rfl, rfl⟩
    | right x q => exact .inr (.inl ⟨q, rfl, rfl, rfl⟩)
    | mix m n => exact .inr (.inr (.inl ⟨m, n, rfl, rfl, rfl, rfl⟩))
    | xim m n => exact .inr (.inr (.inr ⟨m, n, rfl, rfl, rfl, rfl⟩))
  · obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    obtain ⟨r1, r2⟩ := r
    obtain ⟨s1, s2⟩ := s
    dsimp only
    rintro (⟨h, rfl, rfl, rfl⟩ | ⟨h, rfl, rfl, rfl⟩ | ⟨m, n, rfl, rfl, rfl, rfl⟩ |
      ⟨m, n, rfl, rfl, rfl, rfl⟩)
    · exact .left _ h
    · exact .right _ h
    · exact .mix m n
    · exact .xim m n

/-- The moves of a table are turns of single parts, and its squares are turns of two parts. -/
structure Turns (A : Table X) (T : I → X → X → Prop) : Prop where
  step : ∀ p q, A.step p q ↔ ∃ i, T i p q
  square : ∀ p q r s, A.square p q r s ↔
    ∃ i j, i ≠ j ∧ T i p q ∧ T j q r ∧ T j p s ∧ T i s r

theorem Machine.turns (M : Machine I) : Turns M.table M.Turn :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

/-- **Cutting a machine in two.** The parts are divided into two groups by `e`, and `f` divides the
poses in the same way. -/
theorem split_iso {A : Table X} {B : Table Y} {R : Table Z} {TA : I → X → X → Prop}
    {TB : C → Y → Y → Prop} {TR : J → Z → Z → Prop} (hA : Turns A TA) (hB : Turns B TB)
    (hR : Turns R TR) {free : Y → Z → Prop} {f : X → Y × Z} {g : Y × Z → X} {e : I → C ⊕ J}
    (sur : ∀ k, ∃ i, e i = k) (inj : ∀ i j, e i = e j → i = j)
    (hl : ∀ i c, e i = .inl c → ∀ p q, TA i p q ↔ TB c (f p).1 (f q).1 ∧ (f q).2 = (f p).2)
    (hr : ∀ i j, e i = .inr j → ∀ p q, TA i p q ↔ (f q).1 = (f p).1 ∧ TR j (f p).2 (f q).2)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y)
    (ok : ∀ x, A.ok x ↔ (Couple B R free).ok (f x)) :
    Tight A (Couple B R free) f ∧ Tight (Couple B R free) A g := by
  have step : ∀ x y, A.step x y ↔ (Couple B R free).step (f x) (f y) := by
    intro x y
    rw [hA.step]
    refine Iff.trans ?_ coupleStep_iff.symm
    rw [hB.step, hR.step]
    constructor
    · rintro ⟨i, t⟩
      cases k : e i with
      | inl c => obtain ⟨t, h⟩ := (hl i c k _ _).1 t; exact .inl ⟨⟨c, t⟩, h⟩
      | inr j => obtain ⟨h, t⟩ := (hr i j k _ _).1 t; exact .inr ⟨h, j, t⟩
    · rintro (⟨⟨c, t⟩, h⟩ | ⟨h, j, t⟩)
      · obtain ⟨i, k⟩ := sur (.inl c)
        exact ⟨i, (hl i c k _ _).2 ⟨t, h⟩⟩
      · obtain ⟨i, k⟩ := sur (.inr j)
        exact ⟨i, (hr i j k _ _).2 ⟨h, t⟩⟩
  have square : ∀ x y z u, A.square x y z u ↔
      (Couple B R free).square (f x) (f y) (f z) (f u) := by
    intro x y z u
    rw [hA.square]
    refine Iff.trans ?_ coupleSquare_iff.symm
    rw [hB.square, hR.square, hB.step, hB.step, hR.step, hR.step]
    constructor
    · rintro ⟨i, j, ne, t1, t2, t3, t4⟩
      cases k : e i with
      | inl c =>
        cases l : e j with
        | inl d =>
          rw [hl i c k] at t1 t4
          rw [hl j d l] at t2 t3
          exact .inl ⟨⟨c, d, fun h => ne (inj _ _ (by rw [k, l, h])), t1.1, t2.1, t3.1, t4.1⟩,
            t1.2, t2.2.trans t1.2, t3.2⟩
        | inr d =>
          rw [hl i c k] at t1 t4
          rw [hr j d l] at t2 t3
          exact .inr (.inr (.inl ⟨⟨c, t1.1⟩, ⟨d, t3.2⟩, t1.2, t2.1, t4.2, t3.1⟩))
      | inr c =>
        cases l : e j with
        | inl d =>
          rw [hr i c k] at t1 t4
          rw [hl j d l] at t2 t3
          exact .inr (.inr (.inr ⟨⟨d, t3.1⟩, ⟨c, t1.2⟩, t1.1, t4.1, t2.2, t3.2⟩))
        | inr d =>
          rw [hr i c k] at t1 t4
          rw [hr j d l] at t2 t3
          exact .inr (.inl ⟨⟨c, d, fun h => ne (inj _ _ (by rw [k, l, h])), t1.2, t2.2, t3.2, t4.2⟩,
            t1.1, t2.1.trans t1.1, t3.1⟩)
    · rintro (⟨⟨c, d, ne, t1, t2, t3, t4⟩, h1, h2, h3⟩ | ⟨⟨c, d, ne, t1, t2, t3, t4⟩, h1, h2, h3⟩ |
        ⟨⟨c, t⟩, ⟨d, v⟩, h1, h2, h3, h4⟩ | ⟨⟨c, t⟩, ⟨d, v⟩, h1, h2, h3, h4⟩)
      · obtain ⟨i, k⟩ := sur (.inl c)
        obtain ⟨j, l⟩ := sur (.inl d)
        refine ⟨i, j, fun h => ne (Sum.inl.inj (by rw [← k, ← l, h])), ?_, ?_, ?_, ?_⟩
        · exact (hl i c k _ _).2 ⟨t1, h1⟩
        · exact (hl j d l _ _).2 ⟨t2, h2.trans h1.symm⟩
        · exact (hl j d l _ _).2 ⟨t3, h3⟩
        · exact (hl i c k _ _).2 ⟨t4, h2.trans h3.symm⟩
      · obtain ⟨i, k⟩ := sur (.inr c)
        obtain ⟨j, l⟩ := sur (.inr d)
        refine ⟨i, j, fun h => ne (Sum.inr.inj (by rw [← k, ← l, h])), ?_, ?_, ?_, ?_⟩
        · exact (hr i c k _ _).2 ⟨h1, t1⟩
        · exact (hr j d l _ _).2 ⟨h2.trans h1.symm, t2⟩
        · exact (hr j d l _ _).2 ⟨h3, t3⟩
        · exact (hr i c k _ _).2 ⟨h2.trans h3.symm, t4⟩
      · obtain ⟨i, k⟩ := sur (.inl c)
        obtain ⟨j, l⟩ := sur (.inr d)
        refine ⟨i, j, fun h => ?_, ?_, ?_, ?_, ?_⟩
        · rw [h, l] at k; cases k
        · exact (hl i c k _ _).2 ⟨t, h1⟩
        · exact (hr j d l _ _).2 ⟨h2, by rw [h1, h3]; exact v⟩
        · exact (hr j d l _ _).2 ⟨h4, v⟩
        · exact (hl i c k _ _).2 ⟨by rw [h4, h2]; exact t, h3⟩
      · obtain ⟨j, k⟩ := sur (.inl c)
        obtain ⟨i, l⟩ := sur (.inr d)
        refine ⟨i, j, fun h => ?_, ?_, ?_, ?_, ?_⟩
        · rw [h, k] at l; cases l
        · exact (hr i d l _ _).2 ⟨h1, v⟩
        · exact (hl j c k _ _).2 ⟨by rw [h1, h2]; exact t, h3⟩
        · exact (hl j c k _ _).2 ⟨t, h4⟩
        · exact (hr i d l _ _).2 ⟨h2, by rw [h4, h3]; exact v⟩
  refine ⟨.iso gf fg ok step square, .iso fg gf (fun y => ?_) (fun x y => ?_) fun x y z u => ?_⟩
  · rw [ok, fg]
  · rw [step, fg, fg]
  · rw [square, fg, fg, fg, fg]

/-! ### Replacing one part -/

section Replace

variable (M : Machine I) (o : I)

/-- The machine without the part `o`. -/
def Machine.rest : Machine { j // j ≠ o } where
  At j := M.At j.1
  near j := M.near j.1
  fits i j := M.fits i.1 j.1
  sym j := M.sym j.1
  irr j := M.irr j.1

/-- The part `o` at `v` and the other parts at `z` fit together. -/
def Machine.free (v : M.At o) (z : ∀ j : { j // j ≠ o }, M.At j.1) : Prop :=
  M.fits o o v v ∧ ∀ j, M.fits o j.1 v (z j) ∧ M.fits j.1 o (z j) v

/-- **The replacement.** The part `o` leaves and the parts of `K` come. The position `a` of the
new part `c` demands the vertices `v` with `need c a v`. Every demanded vertex has to satisfy
what the old part had to satisfy there. So all conditions are again about one part or two parts. -/
def Machine.replace (K : Machine C) (need : ∀ c, K.At c → M.At o → Prop) :
    Machine ({ j // j ≠ o } ⊕ C) where
  At
    | .inl j => M.At j.1
    | .inr c => K.At c
  near
    | .inl j => M.near j.1
    | .inr c => K.near c
  fits
    | .inl i, .inl j => M.fits i.1 j.1
    | .inl i, .inr c => fun a b => ∀ v, need c b v → M.fits i.1 o a v
    | .inr c, .inl j => fun a b => ∀ v, need c a v → M.fits o j.1 v b
    | .inr c, .inr d => fun a b => K.fits c d a b ∧ ∀ v, need c a v → M.fits o o v v
  sym
    | .inl j => M.sym j.1
    | .inr c => K.sym c
  irr
    | .inl j => M.irr j.1
    | .inr c => K.irr c

theorem track_turns {V : Type} (G : Graph V) : Turns G.track fun (_ : Unit) => G.near where
  step _ _ := ⟨fun h => ⟨(), h⟩, fun ⟨_, h⟩ => h⟩
  square _ _ _ _ := ⟨fun h => h.elim, fun ⟨_, _, h, _⟩ => h rfl⟩

open Classical in
/-- A pose of the other parts together with a position of the part `o`. -/
noncomputable def Machine.glue (q : M.At o × ∀ j : { j // j ≠ o }, M.At j.1) : ∀ i, M.At i :=
  fun i => if h : i = o then h ▸ q.1 else q.2 ⟨i, h⟩

theorem Machine.glue_at (q : M.At o × ∀ j : { j // j ≠ o }, M.At j.1) : M.glue o q o = q.1 := by
  unfold Machine.glue
  rw [dif_pos rfl]

theorem Machine.glue_other (q : M.At o × ∀ j : { j // j ≠ o }, M.At j.1) (j : { j // j ≠ o }) :
    M.glue o q j.1 = q.2 j := by
  unfold Machine.glue
  rw [dif_neg j.2]

variable {M o}

open Classical in
/-- The old machine is one part on a graph with the other parts around it. -/
theorem old_iso {G : Graph (M.At o)} (hG : ∀ a b, M.near o a b ↔ G.near a b) :
    Tight (Couple G.track (M.rest o).table (M.free o)) M.table (M.glue o) := by
  refine (split_iso (M.turns) (track_turns G) (M.rest o).turns
    (f := fun p => (p o, fun j => p j.1)) (g := M.glue o)
    (e := fun i => if h : i = o then .inl () else .inr ⟨i, h⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_).2
  · rintro (_ | j)
    · exact ⟨o, dif_pos rfl⟩
    · exact ⟨j.1, dif_neg j.2⟩
  · intro i j h
    by_cases c : i = o <;> by_cases d : j = o
    · rw [c, d]
    · simp only [dif_pos c, dif_neg d] at h; cases h
    · simp only [dif_neg c, dif_pos d] at h; cases h
    · simp only [dif_neg c, dif_neg d] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
  · intro i c h p q
    by_cases d : i = o
    · subst d
      constructor
      · intro t
        exact ⟨(hG _ _).1 t.1, funext fun j => t.2 j.1 j.2⟩
      · intro t
        exact ⟨(hG _ _).2 t.1, fun j ne => congrFun t.2 ⟨j, ne⟩⟩
    · simp only [dif_neg d] at h; cases h
  · intro i j h p q
    by_cases d : i = o
    · simp only [dif_pos d] at h; cases h
    · simp only [dif_neg d] at h
      obtain rfl := Sum.inr.inj h
      constructor
      · intro t
        exact ⟨t.2 o (Ne.symm d), t.1, fun k ne => t.2 k.1 fun e => ne (Subtype.ext e)⟩
      · intro t
        refine ⟨t.2.1, fun k ne => ?_⟩
        by_cases c : k = o
        · subst c; exact t.1
        · exact t.2.2 ⟨k, c⟩ fun e => ne (congrArg Subtype.val e)
  · intro p
    funext i
    by_cases c : i = o
    · subst c; exact M.glue_at i _
    · exact M.glue_other o _ ⟨i, c⟩
  · intro q
    exact Prod.ext (M.glue_at o q) (funext fun j => M.glue_other o q j)
  · intro p
    constructor
    · intro h
      exact ⟨trivial, fun i j => h i.1 j.1, h o o, fun j => ⟨h o j.1, h j.1 o⟩⟩
    · rintro ⟨_, h1, h2, h3⟩ i j
      by_cases c : i = o <;> by_cases d : j = o
      · subst c; subst d; exact h2
      · subst c; exact (h3 ⟨j, d⟩).1
      · subst d; exact (h3 ⟨i, c⟩).2
      · exact h1 ⟨i, c⟩ ⟨j, d⟩

/-- The new machine is the machine `K` with the other parts around it. -/
theorem new_iso {K : Machine C} {need : ∀ c, K.At c → M.At o → Prop} :
    Tight (M.replace o K need).table (Couple K.table (M.rest o).table fun x z =>
      ∀ v, (∃ c, need c (x c) v) → M.free o v z) fun p => (fun c => p (.inr c), fun j => p (.inl j)) := by
  refine (split_iso (M.replace o K need).turns K.turns (M.rest o).turns
    (g := fun q => fun | .inl j => q.2 j | .inr c => q.1 c)
    (e := fun | .inl j => .inr j | .inr c => .inl c) ?_ ?_ ?_ ?_ ?_ ?_ ?_).1
  · rintro (c | j)
    · exact ⟨.inr c, rfl⟩
    · exact ⟨.inl j, rfl⟩
  · rintro (i | i) (j | j) h <;> cases h <;> rfl
  · rintro (i | i) c h p q
    · cases h
    · obtain rfl := Sum.inl.inj h
      constructor
      · intro t
        exact ⟨⟨t.1, fun j ne => t.2 (.inr j) fun e => ne (Sum.inr.inj e)⟩,
          funext fun j => t.2 (.inl j) (by simp)⟩
      · rintro ⟨t, h⟩
        refine ⟨t.1, ?_⟩
        rintro (j | j) ne
        · exact congrFun h j
        · exact t.2 j fun e => ne (congrArg Sum.inr e)
  · rintro (i | i) c h p q
    · obtain rfl := Sum.inr.inj h
      constructor
      · intro t
        exact ⟨funext fun j => t.2 (.inr j) (by simp),
          t.1, fun j ne => t.2 (.inl j) fun e => ne (Sum.inl.inj e)⟩
      · rintro ⟨h, t⟩
        refine ⟨t.1, ?_⟩
        rintro (j | j) ne
        · exact t.2 j fun e => ne (congrArg Sum.inl e)
        · exact congrFun h j
    · cases h
  · intro p
    funext i
    cases i <;> rfl
  · intro q
    rfl
  · intro p
    constructor
    · intro h
      refine ⟨fun c d => (h (.inr c) (.inr d)).1, fun i j => h (.inl i) (.inl j), ?_⟩
      rintro v ⟨c, k⟩
      exact ⟨(h (.inr c) (.inr c)).2 v k, fun j => ⟨h (.inr c) (.inl j) v k, h (.inl j) (.inr c) v k⟩⟩
    · rintro ⟨h1, h2, h3⟩ (i | i) (j | j)
      · exact h2 i j
      · exact fun v k => ((h3 v ⟨j, k⟩).2 i).2
      · exact fun v k => ((h3 v ⟨i, k⟩).2 j).1
      · exact ⟨h1 i j, fun v k => (h3 v ⟨i, k⟩).1⟩

/-- **Substitution in a machine.** Part `o` moves on the graph `G`. Let the machine `K` read the
cells of `G` tightly, and let the vertices that its single parts demand be exactly the ends of
the cell that it shows. Then the part may be replaced by `K`. All other parts are read as before. -/
theorem replace_part {G : Graph (M.At o)} (hG : ∀ a b, M.near o a b ↔ G.near a b)
    {K : Machine C} {s : (∀ c, K.At c) → M.At o ⊕ G.E} (T : Tight K.table G.split.track s)
    (need : ∀ c, K.At c → M.At o → Prop)
    (demand : ∀ q, K.table.ok q → ∀ v, (∃ c, need c (q c) v) ↔ G.ends (s q) v) :
    ∃ r, Same (M.replace o K need).table M.table r ∧
      (∀ p, r p o = G.round (s fun c => p (.inr c))) ∧ ∀ p (j : { j // j ≠ o }), r p j.1 = p (.inl j) := by
  have one := (new_iso (M := M) (o := o) (K := K) (need := need)).same
  have two := substitution (G := G) (R := (M.rest o).table) (free := M.free o) T
    (fun x v => ∃ c, need c (x c) v) demand
  have three := (old_iso hG).same
  exact ⟨_, (one.comp two).comp three, fun p => M.glue_at o _, fun p j => M.glue_other o _ j⟩

end Replace

/-! ### Counting -/

/-- A list that holds every element of `α` exactly once. -/
structure Listing (α : Type) where
  all : List α
  nodup : all.Nodup
  complete : ∀ a, a ∈ all

/-- The sum of `f` over a list. -/
def total (f : I → Nat) : List I → Nat
  | [] => 0
  | i :: l => f i + total f l

theorem total_append (f : I → Nat) (a b : List I) : total f (a ++ b) = total f a + total f b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons i a ih =>
    show f i + total f (a ++ b) = f i + total f a + total f b
    rw [ih, Nat.add_assoc]

theorem total_map (f : J → Nat) (g : I → J) (a : List I) :
    total f (a.map g) = total (fun i => f (g i)) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.map_cons, total, ih]

theorem total_const (k : Nat) (a : List I) : total (fun _ => k) a = k * a.length := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [total, ih, List.length_cons, Nat.mul_succ]; omega

theorem total_le {f : I → Nat} {i : I} {a : List I} (h : i ∈ a) : f i ≤ total f a := by
  induction a with
  | nil => cases h
  | cons j a ih =>
    simp only [total]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem nodup_map {g : I → J} (inj : ∀ a b, g a = g b → a = b) {a : List I} (h : a.Nodup) :
    (a.map g).Nodup := by
  induction a with
  | nil => exact List.nodup_nil
  | cons i a ih =>
    have h := List.nodup_cons.1 h
    refine List.nodup_cons.2 ⟨fun k => ?_, ih h.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.1 k
    exact h.1 (inj _ _ e ▸ hb)

theorem nodup_append {a b : List I} (ha : a.Nodup) (hb : b.Nodup) (h : ∀ x, x ∈ a → x ∉ b) :
    (a ++ b).Nodup := by
  induction a with
  | nil => exact hb
  | cons i a ih =>
    have ha := List.nodup_cons.1 ha
    refine List.nodup_cons.2 ⟨fun k => ?_, ih ha.2 fun x k => h x (List.mem_cons_of_mem _ k)⟩
    rcases List.mem_append.1 k with k | k
    · exact ha.1 k
    · exact h i (List.mem_cons_self _ _) k

def Listing.sum (a : Listing I) (b : Listing J) : Listing (I ⊕ J) where
  all := a.all.map .inl ++ b.all.map .inr
  nodup := nodup_append (nodup_map (fun _ _ => Sum.inl.inj) a.nodup)
    (nodup_map (fun _ _ => Sum.inr.inj) b.nodup) (by
      intro x h k
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
      obtain ⟨j, _, e⟩ := List.mem_map.1 k
      cases e)
  complete
    | .inl i => List.mem_append.2 (.inl (List.mem_map.2 ⟨i, a.complete i, rfl⟩))
    | .inr j => List.mem_append.2 (.inr (List.mem_map.2 ⟨j, b.complete j, rfl⟩))

theorem Listing.sum_total (a : Listing I) (b : Listing J) (f : I ⊕ J → Nat) :
    total f (a.sum b).all = total (fun i => f (.inl i)) a.all + total (fun j => f (.inr j)) b.all := by
  show total f (a.all.map .inl ++ b.all.map .inr) = _
  rw [total_append, total_map, total_map]

section Drop

variable (o : I)

open Classical in
/-- The list without `o`. -/
noncomputable def drop : List I → List { j // j ≠ o }
  | [] => []
  | i :: l => if h : i = o then drop l else ⟨i, h⟩ :: drop l

theorem drop_same (l : List I) : drop o (o :: l) = drop o l := by
  rw [drop, dif_pos rfl]

theorem drop_other {i : I} (h : i ≠ o) (l : List I) : drop o (i :: l) = ⟨i, h⟩ :: drop o l := by
  rw [drop, dif_neg h]

theorem mem_drop {j : { j // j ≠ o }} {l : List I} : j ∈ drop o l ↔ j.1 ∈ l := by
  induction l with
  | nil => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | cons i l ih =>
    by_cases h : i = o
    · subst h
      rw [drop_same, ih, List.mem_cons]
      exact ⟨.inr, fun k => k.resolve_left j.2⟩
    · rw [drop_other o h, List.mem_cons, List.mem_cons, ih]
      exact or_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩ Iff.rfl

theorem drop_nodup {l : List I} (h : l.Nodup) : (drop o l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    have h := List.nodup_cons.1 h
    by_cases e : i = o
    · subst e; rw [drop_same]; exact ih h.2
    · rw [drop_other o e]
      exact List.nodup_cons.2 ⟨fun k => h.1 ((mem_drop o).1 k), ih h.2⟩

theorem drop_total (f : I → Nat) {l : List I} (h : l.Nodup) :
    (o ∉ l → total (fun j => f j.1) (drop o l) = total f l) ∧
    (o ∈ l → f o + total (fun j => f j.1) (drop o l) = total f l) := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun h => (nomatch h)⟩
  | cons i l ih =>
    have h := List.nodup_cons.1 h
    obtain ⟨h1, h2⟩ := ih h.2
    by_cases e : i = o
    · subst e
      rw [drop_same]
      refine ⟨fun k => absurd (List.mem_cons_self _ _) k, fun _ => ?_⟩
      rw [h1 h.1]; rfl
    · rw [drop_other o e]
      constructor
      · intro k
        have := h1 fun z => k (List.mem_cons_of_mem _ z)
        simp only [total]; omega
      · intro k
        have := h2 ((List.mem_cons.1 k).resolve_left (Ne.symm e))
        simp only [total]; omega

noncomputable def Listing.drop (a : Listing I) : Listing { j // j ≠ o } where
  all := Tracks.drop o a.all
  nodup := drop_nodup o a.nodup
  complete j := (mem_drop o).2 (a.complete j.1)

theorem Listing.drop_total (a : Listing I) (f : I → Nat) :
    f o + total (fun j => f j.1) (a.drop o).all = total f a.all :=
  (Tracks.drop_total o f a.nodup).2 (a.complete o)

end Drop

open Classical in
/-- The place of `a` in a list. -/
noncomputable def place : List I → I → Nat
  | [], _ => 0
  | b :: l, a => if a = b then 0 else place l a + 1

theorem place_lt {a : I} {l : List I} (h : a ∈ l) : place l a < l.length := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rw [place]
    by_cases e : a = b
    · rw [if_pos e]; exact Nat.succ_pos _
    · rw [if_neg e]; exact Nat.succ_lt_succ (ih ((List.mem_cons.1 h).resolve_left e))

theorem place_inj {a b : I} {l : List I} (ha : a ∈ l) (hb : b ∈ l) (h : place l a = place l b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [place, place] at h
    by_cases e : a = c <;> by_cases e' : b = c
    · rw [e, e']
    · rw [if_pos e, if_neg e'] at h; omega
    · rw [if_neg e, if_pos e'] at h; omega
    · rw [if_neg e, if_neg e'] at h
      exact ih ((List.mem_cons.1 ha).resolve_left e) ((List.mem_cons.1 hb).resolve_left e')
        (Nat.succ.inj h)

theorem place_onto {l : List I} (h : l.Nodup) : ∀ k, k < l.length → ∃ a, a ∈ l ∧ place l a = k := by
  induction l with
  | nil => intro k h; exact absurd h (Nat.not_lt_zero _)
  | cons b l ih =>
    have h := List.nodup_cons.1 h
    intro k lt
    cases k with
    | zero => exact ⟨b, List.mem_cons_self _ _, by rw [place, if_pos rfl]⟩
    | succ k =>
      obtain ⟨a, ha, e⟩ := ih h.2 k (Nat.lt_of_succ_lt_succ lt)
      refine ⟨a, List.mem_cons_of_mem _ ha, ?_⟩
      have : a ≠ b := fun z => h.1 (z ▸ ha)
      rw [place, if_neg this, e]

noncomputable def Listing.numbering (a : Listing I) : Numbering I a.all.length where
  num := place a.all
  lt w := place_lt (a.complete w)
  inj := place_inj (a.complete _) (a.complete _)
  onto k h := let ⟨w, _, e⟩ := place_onto a.nodup k h; ⟨w, e⟩

/-! ### The two stand-ins for a part -/

/-- The row of bars for a graph without triangles as a machine. -/
def Row.machine {W : Type} {N : Nat} (H : Graph W) (n : Numbering W N) : Machine W where
  At _ := Nat
  near _ a b := b = a + 1 ∨ a = b + 1
  fits v w a b := a ≤ Row.top n v ∧ 2 ≤ a + n.num v ∧ (n.num w = n.num v + 1 → a = 2 → b ≠ 1) ∧
    (n.num w = n.num v + 2 → a = 2 → b ≠ 0) ∧
    (v ≠ w → a = Row.top n v → b = Row.top n w → H.near v w)
  sym _ _ _ h := h.symm
  irr _ _ h := (by omega : ∀ a : Nat, ¬ (a = a + 1 ∨ a = a + 1)) _ h

theorem Row.machine_table {W : Type} {N : Nat} (H : Graph W) (n : Numbering W N) :
    (Row.machine H n).table = Row.table H n := by
  have : (Row.machine H n).table.ok = (Row.table H n).ok := funext fun q => propext
    ⟨fun h => ⟨fun v => (h v v).1, fun v => (h v v).2.1, fun v w => (h v w).2.2.1,
      fun v w => (h v w).2.2.2.1, fun v w => (h v w).2.2.2.2⟩,
    fun h v w => ⟨h.low v, h.start v, h.one v w, h.two v w, h.post v w⟩⟩
  unfold Machine.table Row.table at this ⊢
  simp only [Table.mk.injEq]
  exact ⟨this, rfl, rfl⟩

/-- A single part on a graph as a machine. -/
def single {V : Type} (G : Graph V) : Machine Unit where
  At _ := V
  near _ := G.near
  fits _ _ _ _ := True
  sym _ _ _ := G.near_symm
  irr _ _ := G.near_irr

theorem single_tight {V : Type} (G : Graph V) : Tight (single G).table G.track fun q => q () := by
  refine .iso (g := fun v _ => v) (fun _ => rfl) (fun _ => rfl)
    (fun _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩) ?_ ?_
  · intro p q
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨(), h, fun _ ne => absurd rfl ne⟩⟩
  · intro p q r s
    exact ⟨fun ⟨_, _, h, _⟩ => h rfl, fun h => h.elim⟩

/-- The graph with a new vertex on every edge has no triangle. -/
theorem split_free {V : Type} (G : Graph V) : G.split.NoTriangle := by
  let side : V ⊕ G.E → Bool := fun | .inl _ => true | .inr _ => false
  have other : ∀ {c d}, G.split.near c d → side c ≠ side d := by
    intro c d h
    obtain ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := G.split_near.1 h
    · exact Bool.noConfusion
    · exact Bool.noConfusion
  intro u v w h1 h2 h3
  have a := other h1
  have b := other h2
  have c := other h3
  revert a b c
  cases side u <;> cases side v <;> cases side w <;> simp

/-! ### The theorem -/

/-- What is known about part `i`, which will become `size` bars. Level 0: it is a straight bar.
Level 1: it moves on a graph without triangles. Level 2: it moves on any finite graph. -/
def Kind (M : Machine I) (i : I) (size : Nat) : Nat → Prop
  | 0 => M.Straight i ∧ size = 1
  | 1 => ∃ G : Graph (M.At i), (∀ a b, M.near i a b ↔ G.near a b) ∧ G.NoTriangle ∧
      ∃ vs : Listing (M.At i), 0 < vs.all.length ∧ size = vs.all.length
  | _ => ∃ G : Graph (M.At i), (∀ a b, M.near i a b ↔ G.near a b) ∧
      ∃ (vs : Listing (M.At i)) (es : Listing G.E), 0 < vs.all.length ∧
        size = vs.all.length + es.all.length

/-- The kind of a part that stays does not change. -/
theorem Kind.stay {M : Machine I} {o : I} {K : Machine C} {need : ∀ c, K.At c → M.At o → Prop}
    (j : { j // j ≠ o }) {size : Nat} : ∀ {level}, Kind M j.1 size level →
      Kind (M.replace o K need) (.inl j) size level
  | 0, h => h
  | 1, h => h
  | _ + 2, h => h

/-- One replacement. -/
theorem one_less {M : Machine I} (all : Listing I) {size level : I → Nat}
    (kind : ∀ i, Kind M i (size i) (level i)) {o : I} (high : level o ≠ 0) :
    ∃ (I' : Type) (M' : Machine I') (all' : Listing I') (size' level' : I' → Nat)
      (r : (∀ i, M'.At i) → ∀ i, M.At i), Same M'.table M.table r ∧
      (∀ i, Kind M' i (size' i) (level' i)) ∧ total size' all'.all = total size all.all ∧
      total level' all'.all < total level all.all := by
  have hk := kind o
  cases k : level o with
  | zero => exact absurd k high
  | succ l =>
    rw [k] at hk
    cases l with
    | zero =>
      -- a graph without triangles becomes a row of bars
      obtain ⟨G, hG, free, vs, pos, e⟩ := hk
      let n := vs.numbering
      obtain ⟨w0, _⟩ := n.onto 0 pos
      have T := Row.tight (H := G) (n := n) pos free w0
      rw [← Row.machine_table] at T
      obtain ⟨r, S, _⟩ := replace_part (M := M) (o := o) hG T
        (fun c a v => a = Row.top n c ∧ v = c) (by
          intro q hq v
          rw [Row.machine_table] at hq
          rw [← Row.read_spec pos free w0 hq v]
          exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨v, h, rfl⟩⟩)
      refine ⟨_, _, (all.drop o).sum vs, fun | .inl j => size j.1 | .inr _ => 1,
        fun | .inl j => level j.1 | .inr _ => 0, r, S, ?_, ?_, ?_⟩
      · rintro (j | c)
        · exact (kind j.1).stay j
        · have low : ∀ a : Nat, a ≤ Row.top n c → a ≤ 3 := fun a h => by
            have := Row.top_cases n c
            omega
          exact ⟨⟨fun a => a, fun h => h, fun _ _ => Iff.rfl, fun a h => low a h.1.1⟩, rfl⟩
      · rw [Listing.sum_total]
        show total (fun j : { j // j ≠ o } => size j.1) _ + total (fun _ => 1) _ = _
        rw [total_const, ← all.drop_total o size, e]; omega
      · rw [Listing.sum_total]
        show total (fun j : { j // j ≠ o } => level j.1) _ + total (fun _ => 0) _ < _
        rw [total_const, ← all.drop_total o level, k]; omega
    | succ l =>
      -- every edge gets a new position in its middle
      obtain ⟨G, hG, vs, es, pos, e⟩ := hk
      obtain ⟨r, S, _⟩ := replace_part (M := M) (o := o) hG (single_tight G.split)
        (fun _ c v => G.ends c v) (fun q _ v => ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩)
      refine ⟨_, _, (all.drop o).sum (⟨[()], by simp, fun _ => by simp⟩ : Listing Unit),
        fun | .inl j => size j.1 | .inr _ => size o,
        fun | .inl j => level j.1 | .inr _ => 1, r, S, ?_, ?_, ?_⟩
      · rintro (j | c)
        · exact (kind j.1).stay j
        · refine ⟨G.split, fun _ _ => Iff.rfl, split_free G, vs.sum es, ?_, ?_⟩
          · show 0 < (vs.all.map _ ++ es.all.map _).length
            rw [List.length_append, List.length_map, List.length_map]; omega
          · show size o = (vs.all.map _ ++ es.all.map _).length
            rw [List.length_append, List.length_map, List.length_map, e]
      · rw [Listing.sum_total]
        show total (fun j : { j // j ≠ o } => size j.1) _ + (size o + 0) = _
        rw [← all.drop_total o size]; omega
      · rw [Listing.sum_total]
        show total (fun j : { j // j ≠ o } => level j.1) _ + (1 + 0) < _
        rw [← all.drop_total o level, k]; omega

theorem all_less : ∀ (k : Nat) {I : Type} (M : Machine I) (all : Listing I) (size level : I → Nat),
    (∀ i, Kind M i (size i) (level i)) → total level all.all ≤ k →
    ∃ (B : Type) (K : Machine B) (bars : Listing B) (r : (∀ b, K.At b) → ∀ i, M.At i),
      Same K.table M.table r ∧ (∀ b, K.Straight b) ∧ bars.all.length = total size all.all := by
  intro k
  induction k with
  | zero =>
    intro I M all size level kind le
    have zero : ∀ i, level i = 0 := fun i => by
      have := total_le (f := level) (all.complete i)
      omega
    have kind : ∀ i, M.Straight i ∧ size i = 1 := fun i => by
      have := kind i
      rw [zero i] at this
      exact this
    refine ⟨I, M, all, fun p => p, .refl _, fun i => (kind i).1, ?_⟩
    have : size = fun _ => 1 := funext fun i => (kind i).2
    rw [this, total_const, Nat.one_mul]
  | succ k ih =>
    intro I M all size level kind le
    by_cases h : ∃ o, level o ≠ 0
    · obtain ⟨o, ho⟩ := h
      obtain ⟨I', M', all', size', level', r, S, kind', e1, e2⟩ := one_less all kind ho
      obtain ⟨B, K, bars, r', S', bar, e3⟩ := ih M' all' size' level' kind' (by omega)
      exact ⟨B, K, bars, _, S'.comp S, bar, e3.trans e1⟩
    · refine ih M all size level kind ?_
      have : level = fun _ => 0 := funext fun i => Classical.byContradiction fun z => h ⟨i, z⟩
      rw [this, total_const]; omega

/-- **Branched and circular tracks are never needed.** Let every part `i` of the machine `M` move
on a finite graph `G i`, which has the vertices `vs i` and the edges `es i`. All conditions concern
one part or two parts and are otherwise arbitrary. Then there is a machine `K` of straight bars
with at most four places each, again with conditions on one or two bars only, and a reading of
its poses by the poses of `M`, such that

* plays show plays, and every play can be played between any two poses over its ends,
* two plays with the same ends are of the same kind exactly when the plays that they show are.

Part `i` costs one bar for every vertex and every edge. If its graph has no triangle, one bar for
every vertex is enough. -/
theorem straight_bars (M : Machine I) (parts : Listing I) (G : ∀ i, Graph (M.At i))
    (hG : ∀ i a b, M.near i a b ↔ (G i).near a b) (vs : ∀ i, Listing (M.At i))
    (es : ∀ i, Listing (G i).E) (some : ∀ i, 0 < (vs i).all.length) (size : I → Nat)
    (cost : ∀ i, size i = (vs i).all.length + (es i).all.length ∨
      ((G i).NoTriangle ∧ size i = (vs i).all.length)) :
    ∃ (B : Type) (K : Machine B) (bars : Listing B) (r : (∀ b, K.At b) → ∀ i, M.At i),
      Same K.table M.table r ∧ (∀ b, K.Straight b) ∧
      bars.all.length = total size parts.all := by
  have kind : ∀ i, ∃ level, Kind M i (size i) level := by
    intro i
    rcases cost i with h | ⟨h, h'⟩
    · exact ⟨2, G i, hG i, vs i, es i, some i, h⟩
    · exact ⟨1, G i, hG i, h, vs i, some i, h'⟩
  obtain ⟨level, kind⟩ := Classical.axiomOfChoice kind
  exact all_less _ M parts size level kind (Nat.le_refl _)

/-- Stacking. If a machine with branched or circular tracks plays the puzzle `P`, then a machine of
straight bars plays it too, with the same counts as in `straight_bars`. -/
theorem straight_bars_play {Y : Type} {P : Table Y} (M : Machine I) {s : (∀ i, M.At i) → Y}
    (plays : Same M.table P s) (parts : Listing I) (G : ∀ i, Graph (M.At i))
    (hG : ∀ i a b, M.near i a b ↔ (G i).near a b) (vs : ∀ i, Listing (M.At i))
    (es : ∀ i, Listing (G i).E) (some : ∀ i, 0 < (vs i).all.length) (size : I → Nat)
    (cost : ∀ i, size i = (vs i).all.length + (es i).all.length ∨
      ((G i).NoTriangle ∧ size i = (vs i).all.length)) :
    ∃ (B : Type) (K : Machine B) (bars : Listing B) (r : (∀ b, K.At b) → Y),
      Same K.table P r ∧ (∀ b, K.Straight b) ∧ bars.all.length = total size parts.all := by
  obtain ⟨B, K, bars, r, same, straight, count⟩ :=
    straight_bars M parts G hG vs es some size cost
  exact ⟨B, K, bars, fun q => s (r q), same.comp plays, straight, count⟩

end Tracks
