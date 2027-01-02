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

/-! ### A checked case tree for forced comparisons

Orders on the stages `0, …, n-1` are given by rows. Bit `y` of row `x` tells
whether `x < y`. A fact `(k, x, y)` says that `x` comes before `y` in the first
list when `k` is true and in the second list otherwise. -/

abbrev Fact := Bool × Nat × Nat

inductive Tree where
  /-- `x` before `y` and `y` before `x` are both known. -/
  | clash (k : Bool) (x y : Nat)
  /-- Use an old comparison. -/
  | old (k : Bool) (x y : Nat) (t : Tree)
  /-- From `x` before `y` before `z`. -/
  | trans (k : Bool) (x y z : Nat) (t : Tree)
  /-- `x` and `y` may not be compared, so the other list reverses them. -/
  | flip (k : Bool) (x y : Nat) (t : Tree)
  /-- Try both orders of `x` and `y` in one list. -/
  | split (k : Bool) (x y : Nat) (l r : Tree)

def less (L : List Nat) (x y : Nat) : Bool := (L.getD x 0).testBit y

/-- `x` and `y` are unrelated and share an upper or a lower bound. -/
def bar (L : List Nat) (x y : Nat) : Bool :=
  !(less L x y) && !(less L y x) && (List.range L.length).any fun u =>
    (less L x u && less L y u) || (less L u x && less L u y)

/-- `E` lists the pairs that are assumed not to be compared. -/
def check (L : List Nat) (E : List (Nat × Nat)) : List Fact → Tree → Bool
  | K, .clash k x y => K.contains (k, x, y) && K.contains (k, y, x)
  | K, .old k x y t => less L x y && decide (x < L.length) && decide (y < L.length) &&
      check L E ((k, x, y) :: K) t
  | K, .trans k x y z t => K.contains (k, x, y) && K.contains (k, y, z) &&
      check L E ((k, x, z) :: K) t
  | K, .flip k x y t => K.contains (k, x, y) && decide (x ≠ y) && decide (x < L.length) &&
      decide (y < L.length) && (E.contains (x, y) || bar L x y) &&
      check L E ((!k, y, x) :: K) t
  | K, .split k x y l r => decide (x ≠ y) && decide (x < L.length) && decide (y < L.length) &&
      check L E ((k, x, y) :: K) l && check L E ((k, y, x) :: K) r

def side (f g : Nat → Nat) (k : Bool) : Nat → Nat := if k then f else g

def Holds (f g : Nat → Nat) (p : Fact) : Prop := side f g p.1 p.2.1 < side f g p.1 p.2.2

/-- The stages `0, …, n-1`. -/
def Upto (n : Nat) (x : Nat) : Prop := x < n

/-- The order given by rows. -/
def Rel (L : List Nat) (x y : Nat) : Prop := less L x y = true

theorem bar_sound {L : List Nat} {f g : Nat → Nat} (pl : Plane (Upto L.length) (Rel L) f g)
    {x y : Nat} (hx : x < L.length) (hy : y < L.length) (h : bar L x y = true) :
    ¬ Below f g x y := by
  intro b
  simp only [bar, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨n1, _⟩, u, hu, c⟩ := h
  have no : ¬ Rel L x y := by unfold Rel; rw [n1]; exact Bool.false_ne_true
  rcases c with ⟨xu, yu⟩ | ⟨ux, uy⟩
  · exact no (pl.inside x y u hx hy hu xu b (pl.keeps y u hy hu yu)).1
  · exact no (pl.inside u x y hu hx hy uy (pl.keeps u x hu hx ux) b).2

theorem check_sound {L : List Nat} {E : List (Nat × Nat)} {f g : Nat → Nat}
    (pl : Plane (Upto L.length) (Rel L) f g) (none : ∀ p, p ∈ E → ¬ Below f g p.1 p.2) :
    ∀ (t : Tree) (K : List Fact), check L E K t = true → (∀ p, p ∈ K → Holds f g p) → False := by
  have inj : ∀ k x y, x < L.length → y < L.length → x ≠ y → side f g k x ≠ side f g k y := by
    intro k x y hx hy ne h
    cases k
    · exact ne (pl.injg x y hx hy h)
    · exact ne (pl.injf x y hx hy h)
  have mem : ∀ {K : List Fact} {p : Fact}, K.contains p = true → (∀ p, p ∈ K → Holds f g p) →
      Holds f g p := fun h a => a _ (List.contains_iff_mem.1 h)
  have push : ∀ {K : List Fact} {p : Fact}, Holds f g p → (∀ p, p ∈ K → Holds f g p) →
      ∀ q, q ∈ p :: K → Holds f g q := by
    intro K p hp a q hq
    cases hq with
    | head => exact hp
    | tail _ h => exact a q h
  intro t
  induction t with
  | clash k x y =>
    intro K h a
    simp only [check, Bool.and_eq_true] at h
    exact Nat.lt_asymm (mem h.1 a) (mem h.2 a)
  | old k x y t ih =>
    intro K h a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨l, hx⟩, hy⟩, c⟩ := h
    have b := pl.keeps x y hx hy l
    refine ih _ c (push ?_ a)
    cases k
    · exact b.2
    · exact b.1
  | trans k x y z t ih =>
    intro K h a
    simp only [check, Bool.and_eq_true] at h
    exact ih _ h.2 (push (Nat.lt_trans (mem h.1.1 a) (mem h.1.2 a)) a)
  | flip k x y t ih =>
    intro K h a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨m, ne⟩, hx⟩, hy⟩, c⟩, d⟩ := h
    have hk : side f g k x < side f g k y := mem m a
    have nb : ¬ Below f g x y := by
      rcases c with c | c
      · exact none (x, y) (List.contains_iff_mem.1 c)
      · exact bar_sound pl hx hy c
    refine ih _ d (push ?_ a)
    show side f g (!k) y < side f g (!k) x
    have i := inj (!k) x y hx hy ne
    cases k
    · have hk' : g x < g y := hk
      have i' : f x ≠ f y := i
      show f y < f x
      rcases Nat.lt_or_gt_of_ne i' with l | l
      · exact absurd ⟨l, hk'⟩ nb
      · exact l
    · have hk' : f x < f y := hk
      have i' : g x ≠ g y := i
      show g y < g x
      rcases Nat.lt_or_gt_of_ne i' with l | l
      · exact absurd ⟨hk', l⟩ nb
      · exact l
  | split k x y l r il ir =>
    intro K h a
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨ne, hx⟩, hy⟩, cl⟩, cr⟩ := h
    rcases Nat.lt_or_gt_of_ne (inj k x y hx hy ne) with s | s
    · exact il _ cl (push s a)
    · exact ir _ cr (push s a)

/-- An accepted tree proves that every plane compares one of the listed pairs. -/
theorem forced_sound {L : List Nat} {E : List (Nat × Nat)} {t : Tree}
    (h : check L E [] t = true) {f g : Nat → Nat}
    (pl : Plane (Upto L.length) (Rel L) f g) : ∃ p, p ∈ E ∧ Below f g p.1 p.2 :=
  Classical.byContradiction fun no => check_sound pl
    (fun p hp b => no ⟨p, hp, b⟩) t [] h (fun p hp => by cases hp)

/-! ### Checks on a list of rows -/

/-- No loops, closed under composition, and nothing outside `0, …, n-1`. -/
def strictly (L : List Nat) : Bool := (List.range L.length).all fun x =>
  decide (L.getD x 0 < 2 ^ L.length) && !(less L x x) &&
    (List.range L.length).all fun y => !(less L x y) || (L.getD y 0 &&& L.getD x 0) == L.getD y 0

theorem less_lt {L : List Nat} (h : strictly L = true) {x y : Nat} (l : Rel L x y) :
    x < L.length ∧ y < L.length := by
  have hx : x < L.length := by
    rcases Nat.lt_or_ge x L.length with q | q
    · exact q
    · unfold Rel less at l
      rw [List.getD_eq_default _ _ q, Nat.zero_testBit] at l
      cases l
  refine ⟨hx, ?_⟩
  have s := List.all_eq_true.1 h x (List.mem_range.2 hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s
  rcases Nat.lt_or_ge y L.length with q | q
  · exact q
  · have small : L.getD x 0 < 2 ^ y :=
      Nat.lt_of_lt_of_le s.1.1 (Nat.pow_le_pow_right (by decide) q)
    unfold Rel less at l
    rw [Nat.testBit_lt_two_pow small] at l
    cases l

theorem strict_of {L : List Nat} (h : strictly L = true) : Strict (Rel L) where
  irrefl x l := by
    have s := List.all_eq_true.1 h x (List.mem_range.2 (less_lt h l).1)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at s
    unfold Rel at l; rw [s.1.2] at l; cases l
  trans x y z l m := by
    have s := List.all_eq_true.1 h x (List.mem_range.2 (less_lt h l).1)
    simp only [Bool.and_eq_true] at s
    have t := List.all_eq_true.1 s.2 y (List.mem_range.2 (less_lt h l).2)
    unfold Rel at l m ⊢
    rw [l] at t
    have t' : L.getD y 0 &&& L.getD x 0 = L.getD y 0 := by simpa using t
    unfold less at m ⊢
    rw [← t', Nat.testBit_and, Bool.and_eq_true] at m
    exact m.2

/-- `a` and `b` are the two lists given as ranks of the stages. -/
def flat (L a b : List Nat) : Bool := (List.range L.length).all fun x =>
  (List.range L.length).all fun z =>
    let lo := fun x y => decide (a.getD x 0 < a.getD y 0) && decide (b.getD x 0 < b.getD y 0)
    (x == z || (a.getD x 0 != a.getD z 0 && b.getD x 0 != b.getD z 0)) &&
    (!(less L x z) || lo x z && (List.range L.length).all fun y =>
      !(lo x y && lo y z) || less L x y && less L y z)

theorem flat_sound {L a b : List Nat} (h : flat L a b = true) :
    Plane (Upto L.length) (Rel L) (a.getD · 0) (b.getD · 0) := by
  have at_ : ∀ x z, x < L.length → z < L.length → _ := fun x z hx hz =>
    List.all_eq_true.1 (List.all_eq_true.1 h x (List.mem_range.2 hx)) z (List.mem_range.2 hz)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, Bool.and_eq_false_iff, decide_eq_true_eq,
    decide_eq_false_iff_not] at at_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy e
    rcases (at_ x y hx hy).1 with r | r
    · exact r
    · exact absurd e r.1
  · intro x y hx hy e
    rcases (at_ x y hx hy).1 with r | r
    · exact r
    · exact absurd e r.2
  · intro x y hx hy l
    rcases (at_ x y hx hy).2 with r | r
    · unfold Rel at l; rw [r] at l; cases l
    · exact r.1
  · intro x y z hx hy hz l p q
    rcases (at_ x z hx hz).2 with r | r
    · unfold Rel at l; rw [r] at l; cases l
    · rcases r.2 y hy with s | s
      · rcases s with s | s
        · rcases s with s | s
          · exact absurd p.1 s
          · exact absurd p.2 s
        · rcases s with s | s
          · exact absurd q.1 s
          · exact absurd q.2 s
      · exact s

/-- A stage that occurs in no row is minimal. -/
def lowest (L : List Nat) (x : Nat) : Bool := decide (x < L.length) &&
  (List.range L.length).all fun y => !(less L y x)

theorem lowest_sound {L : List Nat} {x : Nat} (h : lowest L x = true) :
    Minimal (Upto L.length) (Rel L) x := by
  simp only [lowest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  exact ⟨h.1, fun y hy l => by unfold Rel at l; rw [h.2 y hy] at l; cases l⟩

/-- Everything needed to recognize an exception in which `m` is always below `n`. -/
theorem exception_of {L a b : List Nat} {m n : Nat} {t : Tree}
    (h : (flat L a b && lowest L m && lowest L n && check L [(m, n)] [] t) = true) :
    Exception (Upto L.length) (Rel L) ∧
    ∀ f g, Plane (Upto L.length) (Rel L) f g → Below f g m n := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have all : ∀ f g, Plane (Upto L.length) (Rel L) f g → Below f g m n := by
    intro f g pl
    obtain ⟨p, hp, b⟩ := forced_sound h4 pl
    rw [List.mem_singleton.1 hp] at b
    exact b
  exact ⟨⟨⟨_, _, flat_sound h1⟩, fun ⟨f, g, pl, ap⟩ =>
    ap m n (lowest_sound h2) (lowest_sound h3) (all f g pl)⟩, all⟩

/-! ### The twelve stages

The stages `l W m U a n r b R Q H V` have the numbers `0, …, 11`. -/

def twelve : List Nat := [1306, 1032, 2056, 0, 1024, 1280, 3968, 1280, 1024, 3072, 0, 0]

/-- The ranks in the lists `l W m U a n r b R Q H V` and `r Q m V b n l R a W H U`. -/
def firstRank : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def secondRank : List Nat := [6, 9, 2, 11, 8, 5, 0, 4, 7, 1, 10, 3]

def twelveTree : Tree :=
  (.old true 0 1 (.old true 0 4 (.old true 0 8 (.old true 1 3 (.old true 2 3 (.old true 2 11
  (.old true 4 10 (.old true 5 8 (.old true 6 7 (.old true 6 8 (.old true 6 9 (.old true 7 8
  (.old true 8 10 (.old true 9 11 (.old false 0 1 (.old false 0 4 (.old false 0 8 (.old false
  1 3 (.old false 2 3 (.old false 2 11 (.old false 4 10 (.old false 5 8 (.old false 6 7 (.old
  false 6 8 (.old false 6 9 (.old false 7 8 (.old false 8 10 (.old false 9 11 (.split true 0 5
  (.flip true 0 5 (.trans false 5 0 1 (.trans false 5 0 4 (.flip false 5 1 (.flip false 5 4
  (.trans true 1 5 8 (.flip true 1 8 (.trans false 8 1 3 (.trans false 6 8 1 (.flip false 8 3
  (.flip false 6 1 (.trans true 3 8 10 (.trans true 0 1 6 (.flip true 3 10 (.trans true 0 6 9
  (.trans false 4 10 3 (.flip true 0 9 (.flip false 4 3 (.trans false 9 0 8 (.trans true 2 3 4
  (.flip false 9 8 (.trans true 2 4 5 (.trans true 5 8 9 (.trans true 7 8 9 (.flip true 2 5
  (.flip true 5 9 (.trans true 7 9 11 (.trans false 5 2 11 (.trans false 6 9 5 (.flip true 7
  11 (.flip false 6 5 (.trans false 5 11 7 (.trans true 5 6 7 (.flip false 5 7 (.clash true 7
  5))))))))))))))))))))))))))))))))))) (.trans true 5 0 1 (.trans true 5 0 4 (.flip true 5 1
  (.flip true 5 4 (.trans false 1 5 8 (.flip false 1 8 (.trans true 8 1 3 (.trans true 6 8 1
  (.flip true 8 3 (.flip true 6 1 (.trans false 3 8 10 (.trans false 0 1 6 (.flip false 3 10
  (.trans false 0 6 9 (.trans true 4 10 3 (.flip false 0 9 (.flip true 4 3 (.trans true 9 0 8
  (.trans false 2 3 4 (.flip true 9 8 (.trans false 2 4 5 (.trans false 5 8 9 (.trans false 7
  8 9 (.flip false 2 5 (.flip false 5 9 (.trans false 7 9 11 (.trans true 5 2 11 (.trans true
  6 9 5 (.flip false 7 11 (.flip true 6 5 (.trans true 5 11 7 (.trans false 5 6 7 (.flip true
  5 7 (.clash false 7 5)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem twelve_strict : Strict (Rel twelve) := strict_of (by decide)

/-- The order on twelve stages has a plane. In each of its planes the minimal
stage `m`, number 2, comes below the minimal stage `n`, number 5. -/
theorem twelve_forces : Exception (Upto 12) (Rel twelve) ∧
    ∀ f g, Plane (Upto 12) (Rel twelve) f g → Below f g 2 5 :=
  exception_of (L := twelve) (a := firstRank) (b := secondRank) (t := twelveTree) (by decide)

/-- From twelve stages on there are exceptions of every size. -/
theorem every_size (n : Nat) (h : 12 ≤ n) : Exception (Upto n) (Rel twelve) := by
  induction n, h using Nat.le_induction with
  | base => exact twelve_forces.1
  | succ n hn ih =>
    have big : ∀ x, Rel twelve x n → False := fun x l => by
      have := (less_lt (L := twelve) (by decide) l).2
      have e : twelve.length = 12 := rfl
      omega
    have big' : ∀ x, Rel twelve n x → False := fun x l => by
      have := (less_lt (L := twelve) (by decide) l).1
      have e : twelve.length = 12 := rfl
      omega
    have r := exception_pad ⟨List.range n, fun x hx => List.mem_range.2 hx⟩ ih (p := n)
      (Nat.lt_irrefl n) big big'
    have e : (fun x => Upto n x ∨ x = n) = Upto (n + 1) := by
      funext x; apply propext; unfold Upto; omega
    rwa [e] at r

end ComparableStarts
