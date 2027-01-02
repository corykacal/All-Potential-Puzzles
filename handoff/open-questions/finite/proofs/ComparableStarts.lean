-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-
When must a plane compare two starting stages?

A finite strict order `lt` lives on the stages satisfying `S`. A plane is a pair
of rank functions `f`, `g` with values in `Nat`, without ties. It compares `x`
with `y` when `x` comes first in both. It must keep every old comparison and may
add others, but no old interval may receive an outsider. An exception is an order
that has such a plane, while every such plane compares two of its minimal stages.

Contents
* `plane_restrict`        : a plane restricts to every subset of stages.
* `exception_has_no_parts`: an exception with a proper block of at least two
                            stages contains a smaller exception. A block is a
                            set that no outside stage can tell apart.
* `exception_pad`         : an isolated stage can always be added.
* `forced_sound`          : a checked case tree proves that a comparison is forced.
* `twelve_forces`         : one twelve-stage order where `m` is below `n` always.
* `every_size`            : exceptions exist with n stages for every n ≥ 12.
-/

namespace ComparableStarts

variable {V : Type}

/-- `x` comes before `y` in both lists. -/
def Below (f g : V → Nat) (x y : V) : Prop := f x < f y ∧ g x < g y

/-- A strict order. -/
structure Strict (lt : V → V → Prop) : Prop where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z

/-- Two lists of the stages in `S` whose common order contains `lt` and puts no
outsider into an old interval. -/
structure Plane (S : V → Prop) (lt : V → V → Prop) (f g : V → Nat) : Prop where
  injf : ∀ x y, S x → S y → f x = f y → x = y
  injg : ∀ x y, S x → S y → g x = g y → x = y
  keeps : ∀ x y, S x → S y → lt x y → Below f g x y
  inside : ∀ x y z, S x → S y → S z → lt x z → Below f g x y → Below f g y z →
    lt x y ∧ lt y z

/-- No stage of `S` is below `x`. -/
def Minimal (S : V → Prop) (lt : V → V → Prop) (x : V) : Prop :=
  S x ∧ ∀ y, S y → ¬ lt y x

/-- No two minimal stages are compared by the plane. -/
def Apart (S : V → Prop) (lt : V → V → Prop) (f g : V → Nat) : Prop :=
  ∀ x y, Minimal S lt x → Minimal S lt y → ¬ Below f g x y

def HasPlane (S : V → Prop) (lt : V → V → Prop) : Prop :=
  ∃ f g, Plane S lt f g

def HasApart (S : V → Prop) (lt : V → V → Prop) : Prop :=
  ∃ f g, Plane S lt f g ∧ Apart S lt f g

/-- A plane exists, and every plane compares two minimal stages. -/
def Exception (S : V → Prop) (lt : V → V → Prop) : Prop :=
  HasPlane S lt ∧ ¬ HasApart S lt

/-! ### Passing to fewer stages -/

theorem plane_restrict {S T : V → Prop} {lt : V → V → Prop} {f g : V → Nat}
    (h : Plane S lt f g) (sub : ∀ x, T x → S x) : Plane T lt f g where
  injf x y hx hy := h.injf x y (sub x hx) (sub y hy)
  injg x y hx hy := h.injg x y (sub x hx) (sub y hy)
  keeps x y hx hy := h.keeps x y (sub x hx) (sub y hy)
  inside x y z hx hy hz := h.inside x y z (sub x hx) (sub y hy) (sub z hz)

/-- All stages of `S` occur in one finite list. -/
def Fin' (S : V → Prop) : Prop := ∃ l : List V, ∀ x, S x → x ∈ l

theorem bounded {S : V → Prop} (fin : Fin' S) (f : V → Nat) :
    ∃ N, ∀ x, S x → f x < N := by
  obtain ⟨l, hl⟩ := fin
  have key : ∀ l : List V, ∃ N, ∀ x, x ∈ l → f x < N := by
    intro l
    induction l with
    | nil => exact ⟨0, fun x hx => by cases hx⟩
    | cons a t ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + f a + 1, fun x hx => ?_⟩
      cases hx with
      | head => omega
      | tail _ h => have := hN x h; omega
  obtain ⟨N, hN⟩ := key l
  exact ⟨N, fun x hx => hN x (hl x hx)⟩

/-! ### Blocks -/

/-- `M` is a block of `S`: every stage of `S` outside `M` stands in the same
relation to all stages of `M`. -/
structure Block (S M : V → Prop) (lt : V → V → Prop) : Prop where
  sub : ∀ x, M x → S x
  above : ∀ u x y, S u → ¬ M u → M x → M y → lt x u → lt y u
  below : ∀ u x y, S u → ¬ M u → M x → M y → lt u x → lt u y

/-- The stages left when the block is replaced by its member `c`. -/
def Shrunk (S M : V → Prop) (c : V) (x : V) : Prop := S x ∧ (M x → x = c)

open Classical in
/-- Replace every stage of the block by `c`. -/
noncomputable def rep (M : V → Prop) (c x : V) : V := if M x then c else x

open Classical in
/-- Put the list `a` of the block in the place of `c` in the list `f`. -/
noncomputable def splice (M : V → Prop) (c : V) (N : Nat) (f a : V → Nat) (x : V) : Nat :=
  N * f (rep M c x) + (if M x then a x else 0)

theorem rep_in {M : V → Prop} {c x : V} (h : M x) : rep M c x = c := by
  simp [rep, h]
theorem rep_out {M : V → Prop} {c x : V} (h : ¬ M x) : rep M c x = x := by
  simp [rep, h]

theorem lex_lt {N p q a b : Nat} (h : p < q) (ha : a < N) : N * p + a < N * q + b := by
  have h1 : N * (p + 1) ≤ N * q := Nat.mul_le_mul_left N h
  have h2 : N * (p + 1) = N * p + N := Nat.mul_succ N p
  omega

theorem splice_lt {M : V → Prop} {c : V} {N : Nat} {f a : V → Nat} {x y : V}
    (pos : 0 < N) (bd : ∀ x, M x → a x < N) (h : f (rep M c x) < f (rep M c y)) :
    splice M c N f a x < splice M c N f a y := by
  unfold splice
  apply lex_lt h
  split
  · exact bd x ‹_›
  · exact pos

theorem splice_same {M : V → Prop} {c : V} {N : Nat} {f a : V → Nat} {x y : V}
    (hx : M x) (hy : M y) :
    splice M c N f a x < splice M c N f a y ↔ a x < a y := by
  simp only [splice, rep_in hx, rep_in hy, hx, hy, if_true]
  omega

/-- The spliced lists agree with the short ones on different representatives. -/
theorem splice_ne {M : V → Prop} {c : V} {N : Nat} {f a : V → Nat} {x y : V}
    (pos : 0 < N) (bd : ∀ x, M x → a x < N) (ne : f (rep M c x) ≠ f (rep M c y)) :
    splice M c N f a x < splice M c N f a y ↔ f (rep M c x) < f (rep M c y) := by
  constructor
  · intro h
    rcases Nat.lt_or_gt_of_ne ne with l | l
    · exact l
    · have := splice_lt (x := y) (y := x) pos bd l; omega
  · exact splice_lt pos bd

/-- If the shortened order and the block both have planes that keep their
minimal stages apart, and the whole order has a plane, then the whole order has
a plane that keeps its minimal stages apart. -/
theorem join_block {S M : V → Prop} {lt : V → V → Prop} (so : Strict lt) (fin : Fin' S)
    (bl : Block S M lt) {c : V} (hc : M c) (whole : HasPlane S lt)
    (short : HasApart (Shrunk S M c) lt) (part : HasApart M lt) : HasApart S lt := by
  -- Choose the lists of the block. If an outside stage is comparable to the
  -- block then the block has no new comparison in the given plane.
  have pick : ∃ a b, Plane M lt a b ∧ Apart M lt a b ∧
      ((∀ x y, M x → M y → Below a b x y → lt x y) ∨
       (∀ u x, S u → ¬ M u → M x → ¬ lt x u ∧ ¬ lt u x)) := by
    by_cases touch : ∃ u x, S u ∧ ¬ M u ∧ M x ∧ (lt x u ∨ lt u x)
    · obtain ⟨u, x, hu, nu, hx, hux⟩ := touch
      obtain ⟨a, b, pl⟩ := whole
      have exact_ : ∀ y z, M y → M z → Below a b y z → lt y z := by
        intro y z hy hz hyz
        rcases hux with h | h
        · have yu := bl.above u x y hu nu hx hy h
          have zu := bl.above u x z hu nu hx hz h
          exact (pl.inside y z u (bl.sub y hy) (bl.sub z hz) hu yu hyz
            (pl.keeps z u (bl.sub z hz) hu zu)).1
        · have uy := bl.below u x y hu nu hx hy h
          have uz := bl.below u x z hu nu hx hz h
          exact (pl.inside u y z hu (bl.sub y hy) (bl.sub z hz) uz
            (pl.keeps u y hu (bl.sub y hy) uy) hyz).2
      exact ⟨a, b, plane_restrict pl bl.sub,
        fun y z my mz h => mz.2 y my.1 (exact_ y z my.1 mz.1 h), Or.inl exact_⟩
    · obtain ⟨a, b, pl, ap⟩ := part
      refine ⟨a, b, pl, ap, Or.inr fun u x hu nu hx => ⟨fun h => ?_, fun h => ?_⟩⟩
      · exact touch ⟨u, x, hu, nu, hx, Or.inl h⟩
      · exact touch ⟨u, x, hu, nu, hx, Or.inr h⟩
  obtain ⟨a, b, pm, am, alt⟩ := pick
  obtain ⟨f, g, pq, aq⟩ := short
  have finM : Fin' M := by
    obtain ⟨l, hl⟩ := fin; exact ⟨l, fun x hx => hl x (bl.sub x hx)⟩
  obtain ⟨N1, h1⟩ := bounded finM a
  obtain ⟨N2, h2⟩ := bounded finM b
  have pos : 0 < N1 + N2 + 1 := by omega
  have ha : ∀ x, M x → a x < N1 + N2 + 1 := fun x hx => by have := h1 x hx; omega
  have hb : ∀ x, M x → b x < N1 + N2 + 1 := fun x hx => by have := h2 x hx; omega
  generalize N1 + N2 + 1 = N at pos ha hb
  -- Facts about representatives.
  have rS : ∀ x, S x → Shrunk S M c (rep M c x) := by
    intro x hx
    by_cases mx : M x
    · rw [rep_in mx]; exact ⟨bl.sub c hc, fun _ => rfl⟩
    · rw [rep_out mx]; exact ⟨hx, fun h => absurd h mx⟩
  have same : ∀ x y, rep M c x = rep M c y → x = y ∨ (M x ∧ M y) := by
    intro x y h
    by_cases mx : M x <;> by_cases my : M y
    · exact Or.inr ⟨mx, my⟩
    · rw [rep_in mx, rep_out my] at h; exact absurd (h ▸ hc) my
    · rw [rep_out mx, rep_in my] at h; exact absurd (h ▸ hc) mx
    · rw [rep_out mx, rep_out my] at h; exact Or.inl h
  have rlt : ∀ x y, S x → S y → rep M c x ≠ rep M c y →
      (lt x y ↔ lt (rep M c x) (rep M c y)) := by
    intro x y hx hy ne
    by_cases mx : M x <;> by_cases my : M y
    · rw [rep_in mx, rep_in my] at ne; exact absurd rfl ne
    · rw [rep_in mx, rep_out my]
      exact ⟨bl.above y x c hy my mx hc, bl.above y c x hy my hc mx⟩
    · rw [rep_out mx, rep_in my]
      exact ⟨bl.below x y c hx mx my hc, bl.below x c y hx mx hc my⟩
    · rw [rep_out mx, rep_out my]
  have nef : ∀ x y, S x → S y → rep M c x ≠ rep M c y → f (rep M c x) ≠ f (rep M c y) :=
    fun x y hx hy ne h => ne (pq.injf _ _ (rS x hx) (rS y hy) h)
  have neg : ∀ x y, S x → S y → rep M c x ≠ rep M c y → g (rep M c x) ≠ g (rep M c y) :=
    fun x y hx hy ne h => ne (pq.injg _ _ (rS x hx) (rS y hy) h)
  -- Comparisons of the spliced lists.
  have cross : ∀ x y, S x → S y → rep M c x ≠ rep M c y →
      (Below (splice M c N f a) (splice M c N g b) x y ↔
        Below f g (rep M c x) (rep M c y)) := by
    intro x y hx hy ne
    unfold Below
    rw [splice_ne pos ha (nef x y hx hy ne), splice_ne pos hb (neg x y hx hy ne)]
  have within : ∀ x y, M x → M y →
      (Below (splice M c N f a) (splice M c N g b) x y ↔ Below a b x y) := by
    intro x y hx hy
    unfold Below
    rw [splice_same hx hy, splice_same hx hy]
  have irr : ∀ x, ¬ Below (splice M c N f a) (splice M c N g b) x x :=
    fun x h => Nat.lt_irrefl _ h.1
  refine ⟨splice M c N f a, splice M c N g b, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x y hx hy h
    by_cases e : rep M c x = rep M c y
    · rcases same x y e with r | ⟨mx, my⟩
      · exact r
      · apply pm.injf x y mx my
        have p := splice_same (c := c) (N := N) (f := f) (a := a) mx my
        have q := splice_same (c := c) (N := N) (f := f) (a := a) my mx
        omega
    · have p := splice_ne (a := a) pos ha (nef x y hx hy e)
      have q := splice_ne (a := a) pos ha (Ne.symm (nef x y hx hy e))
      have := nef x y hx hy e
      omega
  · intro x y hx hy h
    by_cases e : rep M c x = rep M c y
    · rcases same x y e with r | ⟨mx, my⟩
      · exact r
      · apply pm.injg x y mx my
        have p := splice_same (c := c) (N := N) (f := g) (a := b) mx my
        have q := splice_same (c := c) (N := N) (f := g) (a := b) my mx
        omega
    · have p := splice_ne (a := b) pos hb (neg x y hx hy e)
      have q := splice_ne (a := b) pos hb (Ne.symm (neg x y hx hy e))
      have := neg x y hx hy e
      omega
  · intro x y hx hy h
    by_cases e : rep M c x = rep M c y
    · rcases same x y e with r | ⟨mx, my⟩
      · subst r; exact absurd h (so.irrefl x)
      · exact (within x y mx my).2 (pm.keeps x y mx my h)
    · exact (cross x y hx hy e).2
        (pq.keeps _ _ (rS x hx) (rS y hy) ((rlt x y hx hy e).1 h))
  · intro x y z hx hy hz hxz hxy hyz
    by_cases e1 : rep M c x = rep M c y
    · rcases same x y e1 with r | ⟨mx, my⟩
      · subst r; exact absurd hxy (irr x)
      · by_cases mz : M z
        · exact pm.inside x y z mx my mz hxz ((within x y mx my).1 hxy)
            ((within y z my mz).1 hyz)
        · rcases alt with ex | no
          · exact ⟨ex x y mx my ((within x y mx my).1 hxy),
              bl.above z x y hz mz mx my hxz⟩
          · exact absurd hxz (no z x hz mz mx).1
    · by_cases e2 : rep M c y = rep M c z
      · rcases same y z e2 with r | ⟨my, mz⟩
        · subst r; exact absurd hyz (irr y)
        · by_cases mx : M x
          · exact absurd (by rw [rep_in mx, rep_in my]) e1
          · rcases alt with ex | no
            · exact ⟨bl.below x z y hx mx mz my hxz,
                ex y z my mz ((within y z my mz).1 hyz)⟩
            · exact absurd hxz (no x z hx mx mz).2
      · have p := (cross x y hx hy e1).1 hxy
        have q := (cross y z hy hz e2).1 hyz
        by_cases e3 : rep M c x = rep M c z
        · rw [e3] at p; have := p.1; have := q.1; omega
        · have r := pq.inside _ _ _ (rS x hx) (rS y hy) (rS z hz)
            ((rlt x z hx hz e3).1 hxz) p q
          exact ⟨(rlt x y hx hy e1).2 r.1, (rlt y z hy hz e2).2 r.2⟩
  · intro x y mx my h
    by_cases e : rep M c x = rep M c y
    · rcases same x y e with r | ⟨hx, hy⟩
      · subst r; exact irr x h
      · exact am x y ⟨hx, fun u hu => mx.2 u (bl.sub u hu)⟩
          ⟨hy, fun u hu => my.2 u (bl.sub u hu)⟩ ((within x y hx hy).1 h)
    · have mini : ∀ x, Minimal S lt x → Minimal (Shrunk S M c) lt (rep M c x) := by
        intro x hx
        refine ⟨rS x hx.1, fun u hu l => ?_⟩
        by_cases m : M x
        · rw [rep_in m] at l
          by_cases mu : M u
          · rw [hu.2 mu] at l; exact so.irrefl c l
          · exact hx.2 u hu.1 (bl.below u c x hu.1 mu hc m l)
        · rw [rep_out m] at l; exact hx.2 u hu.1 l
      exact aq _ _ (mini x mx) (mini y my) ((cross x y mx.1 my.1 e).1 h)

/-- An exception with a block contains a smaller exception, either the block or
the order left when the block shrinks to one stage. Both are smaller when the
block has a second stage `d` and misses a stage `e`. -/
theorem exception_has_no_parts {S M : V → Prop} {lt : V → V → Prop} (so : Strict lt)
    (fin : Fin' S) (ex : Exception S lt) (bl : Block S M lt) {c d e : V}
    (hc : M c) (hd : M d) (ne : d ≠ c) (he : S e) (out : ¬ M e) :
    (Exception M lt ∧ S e ∧ ¬ M e) ∨
    (Exception (Shrunk S M c) lt ∧ S d ∧ ¬ Shrunk S M c d) := by
  obtain ⟨⟨f, g, pl⟩, no⟩ := ex
  by_cases h : HasApart M lt
  · refine Or.inr ⟨⟨⟨f, g, plane_restrict pl fun x hx => hx.1⟩, fun h2 => ?_⟩,
      bl.sub d hd, fun h3 => ne (h3.2 hd)⟩
    exact no (join_block so fin bl hc ⟨f, g, pl⟩ h2 h)
  · exact Or.inl ⟨⟨⟨f, g, plane_restrict pl bl.sub⟩, h⟩, he, out⟩

/-- A smallest exception has no block except single stages and everything. -/
theorem smallest_has_no_blocks {S : V → Prop} {lt : V → V → Prop} (so : Strict lt)
    (fin : Fin' S) (ex : Exception S lt)
    (small : ∀ T : V → Prop, (∀ x, T x → S x) → (∃ x, S x ∧ ¬ T x) → ¬ Exception T lt)
    {M : V → Prop} (bl : Block S M lt) :
    (∀ x y, M x → M y → x = y) ∨ (∀ x, S x → M x) := by
  by_cases h : ∀ x, S x → M x
  · exact Or.inr h
  · refine Or.inl fun d c hd hc => Classical.byContradiction fun ne => ?_
    have ⟨e, he⟩ := Classical.not_forall.1 h
    have he' := Classical.not_imp.1 he
    rcases exception_has_no_parts so fin ex bl hc hd ne he'.1 he'.2 with r | r
    · exact small M bl.sub ⟨e, r.2⟩ r.1
    · exact small _ (fun x hx => hx.1) ⟨d, r.2⟩ r.1

/-! ### Adding an isolated stage -/

open Classical in
theorem exception_pad {S : V → Prop} {lt : V → V → Prop} (fin : Fin' S)
    (ex : Exception S lt) {p : V} (hp : ¬ S p) (nl : ∀ x, ¬ lt x p) (nr : ∀ x, ¬ lt p x) :
    Exception (fun x => S x ∨ x = p) lt := by
  obtain ⟨⟨f, g, pl⟩, no⟩ := ex
  constructor
  · obtain ⟨N, hN⟩ := bounded fin f
    have ne : ∀ x, S x → x ≠ p := fun x hx e => hp (e ▸ hx)
    have f1 : ∀ x, S x → (fun x => if x = p then N else f x) x = f x :=
      fun x hx => by simp [ne x hx]
    have g1 : ∀ x, S x → (fun x => if x = p then 0 else g x + 1) x = g x + 1 :=
      fun x hx => by simp [ne x hx]
    have f2 : (fun x => if x = p then N else f x) p = N := by simp
    have g2 : (fun x => if x = p then 0 else g x + 1) p = 0 := by simp
    refine ⟨fun x => if x = p then N else f x, fun x => if x = p then 0 else g x + 1, ?_⟩
    generalize (fun x => if x = p then N else f x) = f' at f1 f2
    generalize (fun x => if x = p then 0 else g x + 1) = g' at g1 g2
    have old : ∀ x y, S x → S y → (Below f' g' x y ↔ Below f g x y) := by
      intro x y hx hy; unfold Below; rw [f1 x hx, f1 y hy, g1 x hx, g1 y hy]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro x y (hx | rfl) (hy | rfl) h
      · rw [f1 x hx, f1 y hy] at h; exact pl.injf x y hx hy h
      · rw [f1 x hx, f2] at h; have := hN x hx; omega
      · rw [f2, f1 y hy] at h; have := hN y hy; omega
      · rfl
    · rintro x y (hx | rfl) (hy | rfl) h
      · rw [g1 x hx, g1 y hy] at h; exact pl.injg x y hx hy (by omega)
      · rw [g1 x hx, g2] at h; omega
      · rw [g2, g1 y hy] at h; omega
      · rfl
    · rintro x y (hx | rfl) (hy | rfl) h
      · exact (old x y hx hy).2 (pl.keeps x y hx hy h)
      · exact absurd h (nl _)
      · exact absurd h (nr _)
      · exact absurd h (nr _)
    · rintro x y z (hx | rfl) (hy | rfl) (hz | rfl) hxz a b
      · exact pl.inside x y z hx hy hz hxz ((old x y hx hy).1 a) ((old y z hy hz).1 b)
      · exact absurd hxz (nl _)
      · have := a.2; rw [g1 x hx, g2] at this; omega
      · exact absurd hxz (nl _)
      all_goals exact absurd hxz (nr _)
  · rintro ⟨f', g', pl', ap⟩
    refine no ⟨f', g', plane_restrict pl' fun x hx => Or.inl hx, fun x y hx hy => ?_⟩
    have up : ∀ x, Minimal S lt x → Minimal (fun x => S x ∨ x = p) lt x := by
      intro x hx
      refine ⟨Or.inl hx.1, ?_⟩
      rintro y (hy | rfl)
      · exact hx.2 y hy
      · exact nr x
    exact ap x y (up x hx) (up y hy)

end ComparableStarts
