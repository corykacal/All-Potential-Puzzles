-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import StepGraphs
/-!
Bars that may be halfway together only when they are joined, and the closed surface that they form
when the bars stand in a ring.

Every bar has the places 0, 1 and 2, and 1 is halfway. A graph `L` on the bars says which bars are
joined. The halfway rule allows two bars to be halfway together only if they are joined.

For every finite graph.
* `halfway_legal`: a pose is legal exactly when its halfway bars are pairwise joined.
* `halfway_cubes`: the legal edges, squares, cubes and so on are exactly the cells of the cubes in
  which some pairwise joined bars run freely from 0 to 2 and all other bars rest at 0 or 2.
* `halfway_connected`: any two legal poses are connected by steps through legal poses.

For a ring of `n ≥ 4` bars, where neighbors are joined.
* `ring_surface`: the legal poses form a closed connected oriented surface of unit squares.
* `ring_orientation`: the orientation is given by the explicit rule `turn`.
* `ring_numbers`: there are 2^(n-2)(4+3n) poses, n 2^(n+1) edges and n 2^n squares. So
  V - E + F = 2^(n-2)(4-n) = 2 - 2g with g = 1+(n-4)2^(n-3).

For plays, with any graph. A flip takes a bar from one end through halfway to the other end. The
player may exchange neighboring flips of joined bars and cancel two equal flips in a row.
* `each_twice`: if every bar is flipped exactly twice, these moves empty the play exactly when no
  two bars that are not joined take turns (a b a b).
* `each_twice_same`: for such plays it never helps to put equal flips in.
* `turns_never`: for the negative half it is enough that two bars take turns. The other bars may be
  flipped any number of times.
* `deforms_iff`, `play_test`: these moves are exactly the deformations of plays of the machine.
  So the test decides whether the play can be deformed through legal poses into doing nothing.
* `five_switches`: the two plays on five switches from the note.

What the words mean. A `Cell` says for each bar that it rests at a place or is free between two
neighboring places. It is legal when all its corners are legal poses. A `ClosedSurface` has a legal
pose, is connected, has no legal cell with three free bars, has exactly two legal squares at every
legal edge and one single cycle of edges and squares around every legal pose, and all its squares
can be turned the same way. `Count S k` says that exactly `k` things satisfy `S`. `Machine`,
`Legal`, `Slide` and `Steps` are those of PairGates.lean, and deformations of plays are those of
StepGraphs.lean. Bars are counted from 0.

Everything here is combinatorial. Not covered: the union of the cells as a topological space, the
classification of surfaces, the group of all closed plays, a test for plays that flip a bar more
than twice, other graphs such as the faces of a dodecahedron, and homology.
See research/universal/manifold_bars.md.
-/
namespace SwitchRing
open PairGates

/-! ## Counting -/

/-- Exactly `k` things satisfy `S`. Some list holds each of them once and nothing else, and has
length `k`. -/
def Count {α : Type} (S : α → Prop) (k : Nat) : Prop :=
  ∃ l : List α, l.Nodup ∧ l.length = k ∧ ∀ x, x ∈ l ↔ S x

/-! ## The machine -/

section
variable {I : Type}

/-- **The halfway rule.** Every bar has the places 0, 1 and 2, and 1 is halfway. Two bars that are
not joined in `L` are never both halfway. -/
def halfway (L : I → I → Prop) : Machine I where
  top _ := 2
  ok i j a b := a = 1 → b = 1 → L i j

/-- A pose is legal exactly when its halfway bars are pairwise joined. -/
theorem halfway_legal {L : I → I → Prop} {p : I → Nat} : (halfway L).Legal p ↔
    (∀ i, p i ≤ 2) ∧ ∀ i j, i ≠ j → p i = 1 → p j = 1 → L i j :=
  ⟨fun h => ⟨h.low,h.fit⟩,fun h => ⟨h.1,h.2⟩⟩

theorem slide_bar {p q : I → Nat} {i j : I} (a : Slide i p q) (b : Slide j p q) : i = j :=
  Classical.byContradiction fun ne => by
    have := b.rest i ne; have := a.one; omega

/-! ## Cells -/

/-- What one bar does in a cell. It rests at the place `a`, or it is free to move between the
neighboring places `a` and `a+1`. -/
inductive Span where
  | rest (a : Nat)
  | move (a : Nat)
  deriving DecidableEq

/-- The places that the bar can take at the corners of the cell. -/
def Span.Has : Span → Nat → Prop
  | .rest a, v => v = a
  | .move a, v => v = a ∨ v = a + 1

/-- A cell of the box of all positions. With no free bar it is a pose, with one a unit edge, with
two a unit square, with three a unit cube, and so on. -/
abbrev Cell (I : Type) := I → Span

/-- The pose `p` is a corner of the cell `c`. -/
def Corner (p : I → Nat) (c : Cell I) : Prop := ∀ i, (c i).Has (p i)

/-- A cell is legal when all its corners are legal poses. -/
def LegalCell (M : Machine I) (c : Cell I) : Prop := ∀ p, Corner p c → M.Legal p

/-- Exactly `d` bars are free in the cell `c`. -/
def Dim (c : Cell I) (d : Nat) : Prop := Count (fun i => ∃ a, c i = .move a) d

/-- `e` is a side of `s`, or `s` itself. Every corner of `e` is a corner of `s`. -/
def Side (e s : Cell I) : Prop := ∀ p, Corner p e → Corner p s

/-- The bar stays between 0 and 2. -/
def Span.In : Span → Prop
  | .rest a => a ≤ 2
  | .move a => a ≤ 1

/-- The bar rests halfway or is free to move. -/
def Span.Inner : Span → Prop
  | .rest a => a = 1
  | .move _ => True

/-- The highest place. -/
def Span.high : Span → Nat
  | .rest a => a
  | .move a => a + 1

theorem Span.high_has (x : Span) : x.Has x.high := by
  cases x with
  | rest a => exact rfl
  | move a => exact Or.inr rfl

/-- The place nearest to halfway. -/
def Span.mid : Span → Nat
  | .rest a => a
  | .move a => if a = 0 then 1 else a

theorem Span.mid_has (x : Span) : x.Has x.mid := by
  cases x with
  | rest a => exact rfl
  | move a =>
    show (if a = 0 then 1 else a) = a ∨ (if a = 0 then 1 else a) = a + 1
    split <;> omega

theorem Span.mid_inner {x : Span} (b : x.In) (h : x.Inner) : x.mid = 1 := by
  cases x with
  | rest a => exact h
  | move a =>
    have : a ≤ 1 := b
    show (if a = 0 then 1 else a) = 1
    split <;> omega

theorem Span.inner_has {x : Span} {v : Nat} (h : x.Has v) (e : v = 1) : x.Inner := by
  cases x with
  | rest a => exact (h : v = a).symm.trans e
  | move a => trivial

/-- **Legal cells.** A cell is legal exactly when every bar stays between 0 and 2 and the bars that
are free or rest halfway are pairwise joined. -/
theorem halfway_cell {L : I → I → Prop} {c : Cell I} : LegalCell (halfway L) c ↔
    (∀ i, (c i).In) ∧ ∀ i j, i ≠ j → (c i).Inner → (c j).Inner → L i j := by
  constructor
  · intro h
    have box : ∀ i, (c i).In := by
      intro i
      have hi : (c i).high ≤ 2 := (h (fun j => (c j).high) fun j => (c j).high_has).low i
      revert hi
      cases c i with
      | rest a => exact id
      | move a => exact fun h => Nat.le_of_succ_le_succ h
    refine ⟨box,?_⟩
    intro i j ne a b
    exact (h (fun j => (c j).mid) fun j => (c j).mid_has).fit i j ne
      (Span.mid_inner (box i) a) (Span.mid_inner (box j) b)
  · intro h p k
    constructor
    · intro i
      have a := h.1 i
      have b := k i
      revert a b
      cases c i with
      | rest a => intro a b; exact (b : p i = _) ▸ a
      | move a =>
        intro a b
        have a : _ ≤ 1 := a
        have b : p i = _ ∨ p i = _ := b
        show p i ≤ 2
        omega
    · intro i j ne a b
      exact h.2 i j ne (Span.inner_has (k i) a) (Span.inner_has (k j) b)

/-- Pairwise joined bars. -/
def Clique (L : I → I → Prop) (s : I → Prop) : Prop := ∀ i j, i ≠ j → s i → s j → L i j

/-- **The space of poses is a union of cubes.** The legal cells are exactly the cells of the cubes
in which the bars of a set `s` of pairwise joined bars run freely from 0 to 2 and every other bar
rests at 0 or at 2. -/
theorem halfway_cubes {L : I → I → Prop} {c : Cell I} : LegalCell (halfway L) c ↔
    ∃ s : I → Prop, Clique L s ∧ ∀ i, (s i ∧ (c i).In) ∨ (c i = .rest 0 ∨ c i = .rest 2) := by
  rw [halfway_cell]
  constructor
  · intro h
    refine ⟨fun i => (c i).Inner,h.2,?_⟩
    intro i
    have a := h.1 i
    revert a
    show (c i).In → ((c i).Inner ∧ (c i).In) ∨ (c i = .rest 0 ∨ c i = .rest 2)
    cases c i with
    | move a => exact fun h => .inl ⟨trivial,h⟩
    | rest a =>
      intro h
      have h : a ≤ 2 := h
      by_cases e : a = 1
      · exact .inl ⟨e,h⟩
      · have : a = 0 ∨ a = 2 := by omega
        rcases this with rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
  · rintro ⟨s,k,h⟩
    have inner : ∀ i, (c i).Inner → s i := by
      intro i a
      rcases h i with b | b | b
      · exact b.1
      · rw [b] at a; cases a
      · rw [b] at a; cases a
    refine ⟨?_,fun i j ne a b => k i j ne (inner i a) (inner j b)⟩
    intro i
    rcases h i with b | b | b
    · exact b.2
    · rw [b]; exact Nat.zero_le 2
    · rw [b]; exact Nat.le_refl 2

end

/-! ## Numbers over all bars -/

/-- The sum of a number for each of `n` bars. -/
def total : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + total n fun i => f i.succ

theorem total_change : ∀ {n : Nat} {f g : Fin n → Nat} (j : Fin n), (∀ l, l ≠ j → f l = g l) →
    total n f + g j = total n g + f j
  | 0, _, _, j, _ => j.elim0
  | n+1, f, g, ⟨0,_⟩, h => by
    have : (fun i : Fin n => f i.succ) = fun i => g i.succ :=
      funext fun i => h _ fun e => by have := congrArg Fin.val e; simp at this
    show f 0 + total n _ + g 0 = g 0 + total n _ + f 0
    rw [this]; omega
  | n+1, f, g, ⟨j+1,hj⟩, h => by
    have a := total_change (f := fun i => f i.succ) (g := fun i => g i.succ) ⟨j,by omega⟩
      fun l ne => h _ fun e => ne (Fin.ext (by have := congrArg Fin.val e; simpa using this))
    have b : f 0 = g 0 := h _ fun e => by have := congrArg Fin.val e; simp at this
    have a : total n (fun i => f i.succ) + g ⟨j+1,hj⟩ = total n (fun i => g i.succ) + f ⟨j+1,hj⟩ := a
    show f 0 + total n _ + g ⟨j+1,hj⟩ = g 0 + total n _ + f ⟨j+1,hj⟩
    omega

/-- Give bar `i` the entry `x` and keep all others. -/
def put {I α : Type} [DecidableEq I] (f : I → α) (i : I) (x : α) : I → α :=
  fun j => if j = i then x else f j

theorem put_at {I α : Type} [DecidableEq I] (f : I → α) (i : I) (x : α) : put f i x i = x := if_pos rfl

theorem put_off {I α : Type} [DecidableEq I] {f : I → α} {i j : I} {x : α} (h : j ≠ i) :
    put f i x j = f j := if_neg h

/-! ## All legal poses are connected -/

section
variable {n : Nat} {L : Fin n → Fin n → Prop} {p q r : Fin n → Nat}

/-- Every legal pose except all bars at 0 has a legal step down. -/
theorem step_down (h : (halfway L).Legal p) {i : Fin n} (hi : p i ≠ 0) :
    ∃ q j, (halfway L).Legal q ∧ Slide j p q ∧ total n q < total n p := by
  have key : ∀ j, p j ≠ 0 → (p j = 1 ∨ ∀ k, p k ≠ 1) →
      ∃ q j, (halfway L).Legal q ∧ Slide j p q ∧ total n q < total n p := by
    intro j hj one
    have low := (halfway_legal.1 h).1
    have fit := (halfway_legal.1 h).2
    have e : ∀ k, k ≠ j → put p j (p j - 1) k = p k := fun k => put_off
    refine ⟨put p j (p j - 1),j,halfway_legal.2 ⟨?_,?_⟩,⟨?_,e⟩,?_⟩
    · intro k
      by_cases c : k = j
      · subst c; rw [put_at]; have := low k; omega
      · rw [e k c]; exact low k
    · intro k l ne
      by_cases c : k = j
      · subst c
        rw [put_at, e l (Ne.symm ne)]
        intro a b
        rcases one with one | one
        · omega
        · exact absurd b (one l)
      · rw [e k c]
        intro a b
        by_cases d : l = j
        · subst d
          rw [put_at] at b
          rcases one with one | one
          · omega
          · exact absurd a (one k)
        · rw [e l d] at b
          exact fit k l ne a b
    · rw [put_at]; omega
    · have := total_change (n := n) j e
      rw [put_at] at this
      omega
  by_cases k : ∃ k, p k = 1
  · obtain ⟨k,hk⟩ := k
    exact key k (by omega) (.inl hk)
  · exact key i hi (.inr fun l e => k ⟨l,e⟩)

theorem steps_join {M : Machine (Fin n)} (a : Steps M p q) (b : Steps M q r) : Steps M p r := by
  induction a with
  | stop => exact b
  | slide lp lq s _ ih => exact .slide lp lq s (ih b)

theorem steps_back {M : Machine (Fin n)} (a : Steps M p q) : Steps M q p := by
  induction a with
  | stop => exact .stop _
  | slide lp lq s _ ih => exact steps_join ih (.slide lq lp s.back (.stop _))

theorem steps_zero : ∀ (m : Nat) (p : Fin n → Nat), total n p ≤ m → (halfway L).Legal p →
    Steps (halfway L) p fun _ => 0
  | m, p, le, h => by
    by_cases z : ∃ i, p i ≠ 0
    · obtain ⟨i,hi⟩ := z
      obtain ⟨q,j,lq,s,lt⟩ := step_down h hi
      cases m with
      | zero => omega
      | succ m => exact .slide h lq s (steps_zero m q (by omega) lq)
    · have : p = fun _ => 0 := funext fun i => Classical.byContradiction fun e => z ⟨i,e⟩
      rw [this]; exact .stop _

/-- **All legal poses are connected**, for every graph `L` on the bars. -/
theorem halfway_connected (L : Fin n → Fin n → Prop) {p q : Fin n → Nat}
    (hp : (halfway L).Legal p) (hq : (halfway L).Legal q) : Steps (halfway L) p q :=
  steps_join (steps_zero _ p (Nat.le_refl _) hp) (steps_back (steps_zero _ q (Nat.le_refl _) hq))

end

section
variable {α β : Type} {S T : α → Prop} {a b k m : Nat}

theorem length_le : ∀ (l : List α), l.Nodup → ∀ m : List α, (∀ x, x ∈ l → x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | x :: l, h, m, s => by
    obtain ⟨u,v,e⟩ := List.append_of_mem (s x (List.mem_cons_self _ _))
    have h := List.pairwise_cons.1 h
    have := length_le l h.2 (u ++ v) (by
      intro y hy
      have a := s y (List.mem_cons_of_mem _ hy)
      rw [e] at a
      rcases List.mem_append.1 a with a | a
      · exact List.mem_append.2 (.inl a)
      · rcases List.mem_cons.1 a with a | a
        · exact absurd a.symm (h.1 y hy)
        · exact List.mem_append.2 (.inr a))
    rw [e]
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

/-- A set has only one number of elements. -/
theorem Count.unique (h : Count S k) (g : Count S m) : k = m := by
  obtain ⟨l,a,rfl,c⟩ := h
  obtain ⟨r,a',rfl,c'⟩ := g
  exact Nat.le_antisymm (length_le l a r fun x h => (c' x).2 ((c x).1 h))
    (length_le r a' l fun x h => (c x).2 ((c' x).1 h))

theorem Count.congr (h : Count S k) (e : ∀ x, S x ↔ T x) : Count T k := by
  obtain ⟨l,a,b,c⟩ := h
  exact ⟨l,a,b,fun x => (c x).trans (e x)⟩

theorem Count.size (h : Count S k) (e : k = m) : Count S m := e ▸ h

theorem Count.none (h : ∀ x, ¬ S x) : Count S 0 :=
  ⟨[],.nil,rfl,fun x => ⟨fun a => (nomatch a),fun a => absurd a (h x)⟩⟩

theorem Count.one {x : α} : Count (fun y => y = x) 1 :=
  ⟨[x],List.pairwise_singleton _ _,rfl,fun _ => List.mem_singleton⟩

theorem Count.or (h : Count S a) (g : Count T b) (d : ∀ x, S x → T x → False) :
    Count (fun x => S x ∨ T x) (a+b) := by
  obtain ⟨l,l1,rfl,l3⟩ := h
  obtain ⟨r,r1,rfl,r3⟩ := g
  refine ⟨l ++ r,List.pairwise_append.2 ⟨l1,r1,?_⟩,List.length_append _ _,?_⟩
  · intro x hx y hy e
    subst e
    exact d x ((l3 x).1 hx) ((r3 x).1 hy)
  · intro x
    rw [List.mem_append, l3, r3]

theorem Count.image (h : Count S k) (f : α → β) (inj : ∀ x y, S x → S y → f x = f y → x = y) :
    Count (fun z => ∃ x, S x ∧ f x = z) k := by
  obtain ⟨l,l1,rfl,l3⟩ := h
  refine ⟨l.map f,List.pairwise_map.2 ?_,List.length_map _ _,?_⟩
  · refine List.Pairwise.imp_of_mem ?_ l1
    intro x y hx hy ne e
    exact ne (inj x y ((l3 x).1 hx) ((l3 y).1 hy) e)
  · intro z
    rw [List.mem_map]
    exact exists_congr fun x => and_congr_left fun _ => l3 x

/-- `n` disjoint families of `k` things each. -/
theorem Count.family : ∀ {n : Nat} {S : Fin n → α → Prop}, (∀ i, Count (S i) k) →
    (∀ i j x, S i x → S j x → i = j) → Count (fun x => ∃ i, S i x) (n*k)
  | 0, _, _, _ => (Count.none fun _ h => h.elim fun i _ => i.elim0).size (Nat.zero_mul _).symm
  | n+1, S, h, d => by
    have g := (h 0).or (Count.family (fun i : Fin n => h i.succ)
      fun i j x a b => Fin.succ_inj.1 (d _ _ x a b)) (by
        intro x a ⟨i,b⟩
        have := congrArg Fin.val (d _ _ x a b)
        simp at this)
    refine (g.congr ?_).size (by rw [Nat.succ_mul, Nat.add_comm])
    intro x
    constructor
    · rintro (a | ⟨i,a⟩)
      · exact ⟨0,a⟩
      · exact ⟨i.succ,a⟩
    · rintro ⟨i,a⟩
      cases i using Fin.cases with
      | zero => exact .inl a
      | succ i => exact .inr ⟨i,a⟩

theorem Count.pairs (h : Count S a) {T : β → Prop} (g : Count T b) :
    Count (fun x : α × β => S x.1 ∧ T x.2) (a*b) := by
  obtain ⟨l,l1,rfl,l3⟩ := h
  have key : ∀ l : List α, l.Nodup → Count (fun x : α × β => x.1 ∈ l ∧ T x.2) (l.length*b) := by
    intro l
    induction l with
    | nil => exact fun _ => (Count.none fun _ h => nomatch h.1).size (Nat.zero_mul _).symm
    | cons y l ih =>
      intro nd
      have nd := List.pairwise_cons.1 nd
      have u := (g.image (fun z => (y,z)) fun x z _ _ e => (Prod.mk.inj e).2).or (ih nd.2) (by
        rintro x ⟨z,_,rfl⟩ k
        exact nd.1 y k.1 rfl)
      refine (u.congr ?_).size (by rw [List.length_cons, Nat.succ_mul, Nat.add_comm])
      rintro ⟨x,z⟩
      rw [List.mem_cons]
      constructor
      · rintro (⟨w,hw,e⟩ | k)
        · cases e; exact ⟨.inl rfl,hw⟩
        · exact ⟨.inr k.1,k.2⟩
      · rintro ⟨e | k,t⟩
        · have e : x = y := e
          subst e; exact .inl ⟨z,t,rfl⟩
        · exact .inr ⟨k,t⟩
  exact (key l l1).congr fun x => and_congr_left fun _ => l3 x.1

/-- The product of a number for each of `n` bars. -/
def prod : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n+1, f => f 0 * prod n fun i => f i.succ

/-- The first entry in front of the others. -/
def front {n : Nat} (x : α) (f : Fin n → α) : Fin (n+1) → α := fun i => Fin.cases x f i

/-- Choosing an entry for every bar separately. -/
theorem Count.choices : ∀ {n : Nat} {S : Fin n → α → Prop} {k : Fin n → Nat},
    (∀ i, Count (S i) (k i)) → Count (fun f : Fin n → α => ∀ i, S i (f i)) (prod n k)
  | 0, _, _, _ => (Count.one (x := fun i => i.elim0)).congr fun _ =>
    ⟨fun _ i => i.elim0,fun _ => funext fun i => i.elim0⟩
  | n+1, S, k, h => by
    have g := ((h 0).pairs (Count.choices fun i : Fin n => h i.succ)).image
      (fun x => front x.1 x.2) (by
        rintro ⟨x,f⟩ ⟨y,g⟩ _ _ e
        have a : x = y := congrFun e 0
        have b : f = g := funext fun i => congrFun e i.succ
        rw [a, b])
    refine g.congr ?_
    intro f
    constructor
    · rintro ⟨⟨x,g⟩,⟨a,b⟩,rfl⟩ i
      cases i using Fin.cases with
      | zero => exact a
      | succ i => exact b i
    · intro a
      refine ⟨(f 0,fun i => f i.succ),⟨a 0,fun i => a i.succ⟩,funext fun i => ?_⟩
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl

theorem prod_two : ∀ n, prod n (fun _ => 2) = 2^n
  | 0 => rfl
  | n+1 => by
    show 2 * prod n (fun _ => 2) = 2^(n+1)
    rw [prod_two n, Nat.pow_succ, Nat.mul_comm]

theorem prod_put : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n) (x : Nat),
    prod n (put f i x) * f i = prod n f * x
  | 0, _, i, _ => i.elim0
  | n+1, f, i, x => by
    cases i using Fin.cases with
    | zero =>
      have e : (fun i : Fin n => put f 0 x i.succ) = fun i => f i.succ :=
        funext fun i => put_off fun e => by have := congrArg Fin.val e; simp at this
      show put f 0 x 0 * prod n (fun i : Fin n => put f 0 x i.succ) * f 0 = _
      rw [e, put_at]
      show _ = f 0 * prod n (fun i => f i.succ) * x
      rw [Nat.mul_right_comm, Nat.mul_comm x, Nat.mul_right_comm]
    | succ i =>
      have e : (fun j : Fin n => put f i.succ x j.succ) = put (fun j => f j.succ) i x := by
        funext j
        show (if j.succ = i.succ then x else f j.succ) = if j = i then x else f j.succ
        by_cases h : j = i
        · rw [if_pos h, if_pos (congrArg _ h)]
        · rw [if_neg h, if_neg fun e => h (Fin.succ_inj.1 e)]
      show put f i.succ x 0 * prod n (fun j : Fin n => put f i.succ x j.succ) * f i.succ = _
      rw [e, put_off (fun e => by have := congrArg Fin.val e; simp at this), Nat.mul_assoc,
        prod_put (fun j => f j.succ) i x, ← Nat.mul_assoc]
      rfl

theorem pow_drop {n : Nat} (h : 1 ≤ n) : 2^n = 2^(n-1)*2 := by
  rw [← Nat.pow_succ]; congr 1; omega

variable {n : Nat} {X Y Z : α → Prop}

theorem Count.all (z : Count Z 2) : Count (fun f : Fin n → α => ∀ i, Z (f i)) (2^n) :=
  (Count.choices fun _ => z).size (prod_two n)

/-- One bar is special. -/
theorem Count.except (i : Fin n) (x : Count X a) (z : Count Z 2) :
    Count (fun f : Fin n → α => X (f i) ∧ ∀ j, j ≠ i → Z (f j)) (a*2^(n-1)) := by
  have h := Count.choices (S := put (fun _ => Z) i X) (k := put (fun _ => 2) i a) (by
    intro j
    by_cases e : j = i
    · subst e; rw [put_at, put_at]; exact x
    · rw [put_off e, put_off e]; exact z)
  refine (h.congr ?_).size ?_
  · intro f
    constructor
    · intro h
      refine ⟨by have := h i; rwa [put_at] at this,?_⟩
      intro j e
      have := h j; rwa [put_off e] at this
    · intro h j
      by_cases e : j = i
      · subst e; rw [put_at]; exact h.1
      · rw [put_off e]; exact h.2 j e
  · have := prod_put (fun _ => 2) i a
    rw [prod_two, pow_drop (by have := i.isLt; omega), Nat.mul_right_comm] at this
    rw [Nat.eq_of_mul_eq_mul_right (by decide) this, Nat.mul_comm]

/-- Two bars are special. -/
theorem Count.except_two {i k : Fin n} (ne : i ≠ k) (x : Count X a) (y : Count Y b)
    (z : Count Z 2) :
    Count (fun f : Fin n → α => X (f i) ∧ Y (f k) ∧ ∀ j, j ≠ i → j ≠ k → Z (f j))
      (a*b*2^(n-2)) := by
  have h := Count.choices (S := put (put (fun _ => Z) i X) k Y)
    (k := put (put (fun _ => 2) i a) k b) (by
    intro j
    by_cases e : j = k
    · subst e; rw [put_at, put_at]; exact y
    · rw [put_off e, put_off e]
      by_cases e : j = i
      · subst e; rw [put_at, put_at]; exact x
      · rw [put_off e, put_off e]; exact z)
  refine (h.congr ?_).size ?_
  · intro f
    constructor
    · intro h
      refine ⟨by have := h i; rwa [put_off ne, put_at] at this,
        by have := h k; rwa [put_at] at this,?_⟩
      intro j e e'
      have := h j; rwa [put_off e', put_off e] at this
    · intro h j
      by_cases e : j = k
      · subst e; rw [put_at]; exact h.2.1
      · rw [put_off e]
        by_cases e' : j = i
        · subst e'; rw [put_at]; exact h.1
        · rw [put_off e']; exact h.2.2 j e' e
  · have l : 2 ≤ n := by
      have := i.isLt; have := k.isLt
      have : i.val ≠ k.val := fun e => ne (Fin.ext e)
      omega
    have s := prod_put (fun _ => 2) i a
    have t := prod_put (put (fun _ => 2) i a) k b
    rw [put_off (Ne.symm ne)] at t
    rw [prod_two, pow_drop (by omega), pow_drop (n := n-1) (by omega)] at s
    have s : prod n (put (fun _ => 2) i a) = 2^(n-1-1)*2*a := by
      rw [Nat.mul_right_comm _ 2 a] at s
      exact Nat.eq_of_mul_eq_mul_right (by decide) s
    rw [s, Nat.mul_right_comm _ 2 a, Nat.mul_right_comm _ 2 b] at t
    rw [Nat.eq_of_mul_eq_mul_right (by decide) t, Nat.mul_assoc, Nat.mul_comm]
    rfl

end

/-! ## Closed surfaces made of legal cells -/

section
variable {I : Type}

/-- A legal unit edge. -/
def Edge (M : Machine I) (c : Cell I) : Prop := LegalCell M c ∧ Dim c 1

/-- A legal unit square. -/
def Square (M : Machine I) (c : Cell I) : Prop := LegalCell M c ∧ Dim c 2

/-- **The edges and squares around `p` form one single cycle.** The legal edges at `p` are
`e 0, ..., e (k-1)`, the legal squares at `p` are `s 0, ..., s (k-1)`, each listed once, and the
square `s b` has exactly the sides `e b` and `e (b+1)` among these edges, where `k` counts as 0. -/
def OneCycle (M : Machine I) (p : I → Nat) : Prop :=
  ∃ (k : Nat) (e s : Nat → Cell I), 3 ≤ k ∧
    (∀ c, (Edge M c ∧ Corner p c) ↔ ∃ a, a < k ∧ e a = c) ∧
    (∀ c, (Square M c ∧ Corner p c) ↔ ∃ a, a < k ∧ s a = c) ∧
    (∀ a b, a < k → b < k → e a = e b → a = b) ∧
    (∀ a b, a < k → b < k → s a = s b → a = b) ∧
    ∀ a b, a < k → b < k → (Side (e a) (s b) ↔ a = b ∨ a = (b+1) % k)

/-- The directed steps `T` run once around the square `s`. -/
def Around (T : (I → Nat) → (I → Nat) → Prop) (s : Cell I) : Prop :=
  ∃ a b c d : I → Nat, [a,b,c,d].Nodup ∧
    (∀ p, Corner p s ↔ p = a ∨ p = b ∨ p = c ∨ p = d) ∧
    (∃ i, Slide i a b) ∧ (∃ i, Slide i b c) ∧ (∃ i, Slide i c d) ∧ (∃ i, Slide i d a) ∧
    ∀ p q, T p q ↔ (p = a ∧ q = b) ∨ (p = b ∧ q = c) ∨ (p = c ∧ q = d) ∨ (p = d ∧ q = a)

/-- **A consistent orientation.** `T s` runs once around each legal square `s`, and two different
legal squares with a common edge run through it in opposite directions. -/
def Orientation (M : Machine I) (T : Cell I → (I → Nat) → (I → Nat) → Prop) : Prop :=
  (∀ s, Square M s → Around (T s) s) ∧
  ∀ s t p q i, Square M s → Square M t → s ≠ t → Slide i p q →
    Corner p s → Corner q s → Corner p t → Corner q t → (T s p q ↔ T t q p)

/-- **The legal poses form a closed connected oriented surface**, built from unit squares. -/
structure ClosedSurface (M : Machine I) : Prop where
  /-- There is a legal pose, and any two are connected by steps through legal poses. -/
  some : ∃ p, M.Legal p
  joined : ∀ p q, M.Legal p → M.Legal q → Steps M p q
  /-- No legal cell has three free bars or more. -/
  flat : ∀ c d, LegalCell M c → Dim c d → d ≤ 2
  /-- Every legal edge is a side of exactly two legal squares. -/
  two_sides : ∀ e, Edge M e → Count (fun s => Square M s ∧ Side e s) 2
  /-- Around every legal pose the edges and squares close up to one cycle. -/
  around : ∀ p, M.Legal p → OneCycle M p
  /-- All squares can be turned the same way. -/
  oriented : ∃ T, Orientation M T

/-! ## Free bars -/

def Span.Free (x : Span) : Prop := ∃ a, x = .move a

theorem dim_one {c : Cell I} : Dim c 1 ↔ ∃ i, ∀ j, (c j).Free ↔ j = i := by
  constructor
  · rintro ⟨l,a,b,h⟩
    match l, b with
    | [i], _ => exact ⟨i,fun j => ((h j).symm.trans List.mem_singleton)⟩
  · rintro ⟨i,h⟩
    exact Count.one.congr fun j => (h j).symm

theorem pair_count {i j : I} (ne : i ≠ j) : Count (fun l => l = i ∨ l = j) 2 :=
  Count.one.or Count.one fun _ a b => ne (a.symm.trans b)

theorem count_two {S : I → Prop} (h : Count S 2) : ∃ i j, i ≠ j ∧ ∀ l, S l ↔ l = i ∨ l = j := by
  obtain ⟨l,a,b,h⟩ := h
  match l, b, a with
  | [i,j], _, a =>
    have := (List.pairwise_cons.1 a).1 j (List.mem_singleton.2 rfl)
    refine ⟨i,j,this,?_⟩
    intro l
    rw [← h l, List.mem_cons, List.mem_singleton]

theorem dim_two {c : Cell I} : Dim c 2 ↔ ∃ i j, i ≠ j ∧ ∀ l, (c l).Free ↔ l = i ∨ l = j :=
  ⟨count_two,fun ⟨_,_,ne,h⟩ => (pair_count ne).congr fun l => (h l).symm⟩

theorem dim_more {c : Cell I} {d : Nat} (h : Dim c d) (m : 2 < d) :
    ∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ (c i).Free ∧ (c j).Free ∧ (c l).Free := by
  obtain ⟨l,a,b,h⟩ := h
  match l, b, a, h with
  | [], b, _, _ => simp at b; omega
  | [_], b, _, _ => simp at b; omega
  | [_,_], b, _, _ => simp at b; omega
  | i :: j :: k :: l, _, a, h =>
    have a1 := (List.pairwise_cons.1 a).1
    have a2 := (List.pairwise_cons.1 (List.pairwise_cons.1 a).2).1
    exact ⟨i,j,k,a1 j (by simp),a1 k (by simp),a2 k (by simp),(h i).1 (by simp),(h j).1 (by simp),
      (h k).1 (by simp)⟩

theorem corner_some (c : Cell I) : ∃ p, Corner p c := ⟨fun i => (c i).mid,fun i => (c i).mid_has⟩

theorem next_mod {k t : Nat} (h : t < k) :
    (t+1 = k ∧ (t+1) % k = 0) ∨ (t+1 < k ∧ (t+1) % k = t+1) := by
  by_cases e : t+1 = k
  · exact .inl ⟨e,by rw [e]; exact Nat.mod_self k⟩
  · exact .inr ⟨by omega,Nat.mod_eq_of_lt (by omega)⟩

/-- A single cycle around a corner puts every edge there into exactly two squares. -/
theorem cycle_sides {M : Machine I} {p : I → Nat} (o : OneCycle M p) {e : Cell I} (he : Edge M e)
    (hp : Corner p e) : Count (fun s => Square M s ∧ Side e s) 2 := by
  obtain ⟨k,f,s,hk,h1,h2,_,h4,h5⟩ := o
  obtain ⟨a,ha,rfl⟩ := (h1 e).1 ⟨he,hp⟩
  have back : ∃ b, b < k ∧ b ≠ a ∧ ∀ c, c < k → (a = c ∨ a = (c+1) % k ↔ c = a ∨ c = b) := by
    by_cases z : a = 0
    · refine ⟨k-1,by omega,by omega,?_⟩
      intro c hc
      have := next_mod hc
      omega
    · refine ⟨a-1,by omega,by omega,?_⟩
      intro c hc
      have := next_mod hc
      omega
  obtain ⟨b,hb,ne,h⟩ := back
  refine (pair_count (i := s a) (j := s b) fun e => ne (h4 a b ha hb e).symm).congr ?_
  intro u
  constructor
  · rintro (rfl | rfl)
    · exact ⟨((h2 _).2 ⟨a,ha,rfl⟩).1,(h5 a a ha ha).2 (.inl rfl)⟩
    · exact ⟨((h2 _).2 ⟨b,hb,rfl⟩).1,(h5 a b ha hb).2 ((h b hb).2 (.inr rfl))⟩
  · rintro ⟨q,d⟩
    obtain ⟨c,hc,rfl⟩ := (h2 u).1 ⟨q,d p hp⟩
    rcases (h c hc).1 ((h5 a c ha hc).1 d) with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-! ## The cells at a pose -/

theorem corner_cell {p : I → Nat} {c : Cell I} (h : Corner p c) {l : I} :
    c l = .rest (p l) ∨ ∃ a, c l = .move a ∧ (Span.move a).Has (p l) := by
  have := h l
  revert this
  cases c l with
  | rest a => intro h; exact .inl (by rw [(h : p l = a)])
  | move a => intro h; exact .inr ⟨a,rfl,h⟩

variable [DecidableEq I] {M : Machine I} {p : I → Nat}

/-- All bars rest at `p`, except that bar `x.1` is free between `x.2` and `x.2+1`. -/
def edgeAt (p : I → Nat) (x : I × Nat) : Cell I := put (fun i => .rest (p i)) x.1 (.move x.2)

/-- All bars rest at `p`, except for the two free bars of `x` and `y`. -/
def squareAt (p : I → Nat) (x y : I × Nat) : Cell I := put (edgeAt p x) y.1 (.move y.2)

theorem free_edge {x : I × Nat} {l : I} {a : Nat} : edgeAt p x l = .move a ↔ (l,a) = x := by
  obtain ⟨i,b⟩ := x
  unfold edgeAt
  by_cases e : l = i
  · subst e
    rw [put_at]
    constructor
    · intro h; exact congrArg (Prod.mk l) (Span.move.inj h).symm
    · intro h; rw [(Prod.mk.inj h).2]
  · rw [put_off e]
    constructor
    · intro h; cases h
    · intro h; exact absurd (Prod.mk.inj h).1 e

theorem free_square {x y : I × Nat} (ne : x.1 ≠ y.1) {l : I} {a : Nat} :
    squareAt p x y l = .move a ↔ (l,a) = x ∨ (l,a) = y := by
  obtain ⟨i,b⟩ := x
  obtain ⟨j,c⟩ := y
  have ne : i ≠ j := ne
  unfold squareAt
  by_cases e : l = j
  · subst e
    rw [put_at]
    constructor
    · intro h; exact .inr (congrArg (Prod.mk l) (Span.move.inj h).symm)
    · rintro (h | h)
      · exact absurd (Prod.mk.inj h).1.symm ne
      · rw [(Prod.mk.inj h).2]
  · rw [put_off e, free_edge]
    constructor
    · exact .inl
    · rintro (h | h)
      · exact h
      · exact absurd (Prod.mk.inj h).1 e

theorem rest_edge {x : I × Nat} {l : I} (h : l ≠ x.1) : edgeAt p x l = .rest (p l) := put_off h

theorem rest_square {x y : I × Nat} {l : I} (h : l ≠ x.1) (g : l ≠ y.1) :
    squareAt p x y l = .rest (p l) := (put_off g).trans (put_off h)

theorem square_swap {x y : I × Nat} (ne : x.1 ≠ y.1) : squareAt p x y = squareAt p y x := by
  funext l
  by_cases a : l = x.1
  · have h : ∀ z w : I × Nat, z.1 ≠ w.1 → l = z.1 → squareAt p z w l = .move z.2 :=
      fun z w n e => (free_square n).2 (.inl (by rw [e]))
    have g : ∀ z w : I × Nat, z.1 ≠ w.1 → l = w.1 → squareAt p z w l = .move w.2 :=
      fun z w n e => (free_square n).2 (.inr (by rw [e]))
    rw [h x y ne a, g y x (Ne.symm ne) a]
  · by_cases b : l = y.1
    · have h : squareAt p x y l = .move y.2 := (free_square ne).2 (.inr (by rw [b]))
      have g : squareAt p y x l = .move y.2 := (free_square (Ne.symm ne)).2 (.inl (by rw [b]))
      rw [h, g]
    · rw [rest_square a b, rest_square b a]

theorem edge_corner {x : I × Nat} : Corner p (edgeAt p x) ↔ (Span.move x.2).Has (p x.1) := by
  constructor
  · intro h; have := h x.1; rwa [free_edge.2 (rfl : (x.1,x.2) = x)] at this
  · intro h l
    by_cases e : l = x.1
    · subst e; rw [free_edge.2 (rfl : (x.1,x.2) = x)]; exact h
    · rw [rest_edge e]; exact rfl

theorem square_corner {x y : I × Nat} (ne : x.1 ≠ y.1) : Corner p (squareAt p x y) ↔
    (Span.move x.2).Has (p x.1) ∧ (Span.move y.2).Has (p y.1) := by
  have hx : squareAt p x y x.1 = .move x.2 := (free_square ne).2 (.inl rfl)
  have hy : squareAt p x y y.1 = .move y.2 := (free_square ne).2 (.inr rfl)
  constructor
  · intro h
    have a := h x.1
    have b := h y.1
    rw [hx] at a; rw [hy] at b
    exact ⟨a,b⟩
  · intro h l
    by_cases e : l = x.1
    · subst e; rw [hx]; exact h.1
    · by_cases e' : l = y.1
      · subst e'; rw [hy]; exact h.2
      · rw [rest_square e e']; exact rfl

theorem edges_at {c : Cell I} (h : Corner p c) (d : Dim c 1) : ∃ x, c = edgeAt p x := by
  obtain ⟨i,hi⟩ := dim_one.1 d
  obtain ⟨a,ha⟩ := (hi i).2 rfl
  refine ⟨(i,a),funext fun l => ?_⟩
  by_cases e : l = i
  · subst e; rw [ha, free_edge.2 rfl]
  · rw [rest_edge (x := (i,a)) e]
    rcases corner_cell h (l := l) with k | ⟨b,k,_⟩
    · exact k
    · exact absurd ((hi l).1 ⟨b,k⟩) e

theorem squares_at {c : Cell I} (h : Corner p c) (d : Dim c 2) :
    ∃ x y, x.1 ≠ y.1 ∧ c = squareAt p x y := by
  obtain ⟨i,j,ne,hi⟩ := dim_two.1 d
  obtain ⟨a,ha⟩ := (hi i).2 (.inl rfl)
  obtain ⟨b,hb⟩ := (hi j).2 (.inr rfl)
  refine ⟨(i,a),(j,b),ne,funext fun l => ?_⟩
  have ne' : (i,a).1 ≠ (j,b).1 := ne
  by_cases e : l = i
  · subst e; rw [ha, (free_square ne').2 (.inl rfl)]
  · by_cases e' : l = j
    · subst e'; rw [hb, (free_square ne').2 (.inr rfl)]
    · rw [rest_square (x := (i,a)) (y := (j,b)) e e']
      rcases corner_cell h (l := l) with k | ⟨b,k,_⟩
      · exact k
      · rcases (hi l).1 ⟨b,k⟩ with k | k
        · exact absurd k e
        · exact absurd k e'

theorem edge_dim (x : I × Nat) : Dim (edgeAt p x) 1 := by
  refine dim_one.2 ⟨x.1,fun l => ⟨?_,?_⟩⟩
  · rintro ⟨a,h⟩; exact congrArg Prod.fst (free_edge.1 h)
  · intro h; exact ⟨x.2,free_edge.2 (by rw [h])⟩

theorem square_dim {x y : I × Nat} (ne : x.1 ≠ y.1) : Dim (squareAt p x y) 2 := by
  refine dim_two.2 ⟨x.1,y.1,ne,fun l => ⟨?_,?_⟩⟩
  · rintro ⟨a,h⟩
    rcases (free_square ne).1 h with h | h
    · exact .inl (congrArg Prod.fst h)
    · exact .inr (congrArg Prod.fst h)
  · rintro (h | h)
    · exact ⟨x.2,(free_square ne).2 (.inl (by rw [h]))⟩
    · exact ⟨y.2,(free_square ne).2 (.inr (by rw [h]))⟩

/-- A free bar of a side is free between the same places in the whole cell. -/
theorem side_free {e s : Cell I} (h : Side e s) {i : I} {a : Nat} (k : e i = .move a) :
    s i = .move a := by
  obtain ⟨q,hq⟩ := corner_some e
  have key : ∀ v, v = a ∨ v = a+1 → (s i).Has v := by
    intro v hv
    have := h (put q i v) (by
      intro j
      by_cases c : j = i
      · subst c; rw [put_at, k]; exact hv
      · rw [put_off c]; exact hq j) i
    rwa [put_at] at this
  have u := key a (.inl rfl)
  have v := key (a+1) (.inr rfl)
  revert u v
  cases s i with
  | rest b => intro u v; have u : a = b := u; have v : a+1 = b := v; omega
  | move b =>
    intro u v
    have u : a = b ∨ a = b+1 := u
    have v : a+1 = b ∨ a+1 = b+1 := v
    have : a = b := by omega
    rw [this]

theorem side_square {x y z : I × Nat} (ne : x.1 ≠ y.1) (c : Corner p (squareAt p x y)) :
    Side (edgeAt p z) (squareAt p x y) ↔ z = x ∨ z = y := by
  constructor
  · intro h
    exact (free_square ne).1 (side_free h (free_edge.2 (rfl : (z.1,z.2) = z)))
  · intro h q hq l
    have a := hq l
    by_cases e : l = z.1
    · subst e
      rw [free_edge.2 (rfl : (z.1,z.2) = z)] at a
      rwa [(free_square ne).2 h]
    · rw [rest_edge e] at a
      rw [(a : q l = p l)]
      exact c l

/-- **From moves to a cycle.** The moves at `p` are listed as `m 0, ..., m (k-1)`, and two of them
span a legal square exactly when they are neighbors in this cyclic list. -/
theorem cycle_of_moves (m : Nat → I × Nat) {k : Nat} (hk : 3 ≤ k)
    (inj : ∀ a b, a < k → b < k → m a = m b → a = b)
    (edges : ∀ x, ((Span.move x.2).Has (p x.1) ∧ LegalCell M (edgeAt p x)) ↔ ∃ t, t < k ∧ m t = x)
    (squares : ∀ s t, s < k → t < k → (((m s).1 ≠ (m t).1 ∧ LegalCell M (squareAt p (m s) (m t))) ↔
      t = (s+1) % k ∨ s = (t+1) % k)) : OneCycle M p := by
  have lt : ∀ t, t < k → (t+1) % k < k := fun t _ => Nat.mod_lt _ (by omega)
  have sq : ∀ t, t < k → _ := fun t h => (squares t ((t+1) % k) h (lt t h)).2 (.inl rfl)
  have has : ∀ t, t < k → (Span.move (m t).2).Has (p (m t).1) := fun t h => ((edges _).2 ⟨t,h,rfl⟩).1
  have cor : ∀ t, t < k → Corner p (squareAt p (m t) (m ((t+1) % k))) := fun t h =>
    (square_corner (sq t h).1).2 ⟨has t h,has _ (lt t h)⟩
  refine ⟨k,fun t => edgeAt p (m t),fun t => squareAt p (m t) (m ((t+1) % k)),hk,?_,?_,?_,?_,?_⟩
  · intro c
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      obtain ⟨x,rfl⟩ := edges_at d b
      obtain ⟨t,ht,e⟩ := (edges x).1 ⟨edge_corner.1 d,a⟩
      exact ⟨t,ht,by rw [← e]⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨((edges _).2 ⟨t,ht,rfl⟩).2,edge_dim _⟩,edge_corner.2 (has t ht)⟩
  · intro c
    constructor
    · rintro ⟨⟨a,b⟩,d⟩
      obtain ⟨x,y,ne,rfl⟩ := squares_at d b
      have hh := (square_corner ne).1 d
      have find : ∀ z, z = x ∨ z = y → (Span.move z.2).Has (p z.1) → ∃ t, t < k ∧ m t = z :=
        fun z hz h => (edges z).1 ⟨h,fun q hq => a q ((side_square ne d).2 hz q hq)⟩
      obtain ⟨s,hs,rfl⟩ := find x (.inl rfl) hh.1
      obtain ⟨t,ht,rfl⟩ := find y (.inr rfl) hh.2
      rcases (squares s t hs ht).1 ⟨ne,a⟩ with e | e
      · subst e; exact ⟨s,hs,rfl⟩
      · subst e; exact ⟨t,ht,square_swap (Ne.symm ne)⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨⟨(sq t ht).2,square_dim (sq t ht).1⟩,cor t ht⟩
  · intro a b ha hb e
    apply inj a b ha hb
    have e : edgeAt p (m a) = edgeAt p (m b) := e
    have : edgeAt p (m b) (m a).1 = .move (m a).2 := by
      rw [← e]; exact free_edge.2 rfl
    exact free_edge.1 this
  · intro a b ha hb e
    have e : squareAt p (m a) (m ((a+1) % k)) = squareAt p (m b) (m ((b+1) % k)) := e
    have u : squareAt p (m b) (m ((b+1) % k)) (m a).1 = .move (m a).2 := by
      rw [← e]; exact (free_square (sq a ha).1).2 (.inl rfl)
    have v : squareAt p (m b) (m ((b+1) % k)) (m ((a+1) % k)).1 = .move (m ((a+1) % k)).2 := by
      rw [← e]; exact (free_square (sq a ha).1).2 (.inr rfl)
    rcases (free_square (sq b hb).1).1 u with u | u
    · exact inj a b ha hb u
    · have u := inj a _ ha (lt b hb) u
      rcases (free_square (sq b hb).1).1 v with v | v
      · have v := inj _ b (lt a ha) hb v
        have := next_mod ha
        have := next_mod hb
        omega
      · have v := inj _ _ (lt a ha) (lt b hb) v
        have := next_mod ha
        have := next_mod hb
        omega
  · intro a b ha hb
    refine (side_square (sq b hb).1 (cor b hb)).trans ?_
    constructor
    · rintro (h | h)
      · exact .inl (inj a b ha hb h)
      · exact .inr (inj a _ ha (lt b hb) h)
    · rintro (h | h)
      · exact .inl (by rw [h])
      · exact .inr (by rw [← h])

end

/-! ## Bars in a ring -/

section
variable {n : Nat}

/-- The next bar in the ring. After the last bar comes the first one. -/
def next (i : Fin n) : Fin n := ⟨(i.val+1) % n,Nat.mod_lt _ (by have := i.isLt; omega)⟩

/-- Neighbors in the ring of `n` bars. -/
def Ring (n : Nat) (i j : Fin n) : Prop := j = next i ∨ i = next j

/-- **Switches in a ring.** `n` bars with the places 0, 1 and 2. Two bars may be halfway together
only if they are neighbors in the ring. -/
def switches (n : Nat) : Machine (Fin n) := halfway (Ring n)

/-- The bar before `i`. -/
def prev (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by have := i.isLt; split <;> omega⟩

theorem next_val (i : Fin n) :
    (i.val+1 = n ∧ (next i).val = 0) ∨ (i.val+1 < n ∧ (next i).val = i.val+1) := next_mod i.isLt

theorem prev_val (i : Fin n) :
    (i.val = 0 ∧ (prev i).val = n-1) ∨ (0 < i.val ∧ (prev i).val = i.val-1) := by
  by_cases h : i.val = 0
  · exact .inl ⟨h,if_pos h⟩
  · exact .inr ⟨by omega,if_neg h⟩

theorem next_prev (i : Fin n) : next (prev i) = i := by
  have := next_val (prev i); have := prev_val i; have := i.isLt
  exact Fin.ext (by omega)

theorem next_inj {i j : Fin n} (h : next i = next j) : i = j := by
  have _h := congrArg Fin.val h
  have := next_val i; have := next_val j
  exact Fin.ext (by omega)

theorem next_eq {i j : Fin n} : i = next j ↔ j = prev i :=
  ⟨fun h => next_inj (by rw [next_prev, h]),fun h => by rw [h, next_prev]⟩

theorem next_ne (h : 2 ≤ n) (i : Fin n) : next i ≠ i := fun e => by
  have _e := congrArg Fin.val e
  have := next_val i; omega

theorem Ring.symm {i j : Fin n} (h : Ring n i j) : Ring n j i := Or.symm h

theorem ring_ne (h : 2 ≤ n) {i j : Fin n} (r : Ring n i j) : i ≠ j := by
  rintro rfl
  rcases r with r | r <;> exact next_ne h _ r.symm

theorem not_both (h : 3 ≤ n) {i j : Fin n} (a : j = next i) (b : i = next j) : False := by
  have _a := congrArg Fin.val a; have _b := congrArg Fin.val b
  have := next_val i; have := next_val j; omega

/-- A ring of four bars or more has no three bars that are pairwise neighbors. -/
theorem no_triangle (h : 4 ≤ n) {i j l : Fin n} (a : Ring n i j) (b : Ring n i l)
    (c : Ring n j l) : False := by
  have ni := next_val i; have nj := next_val j; have nl := next_val l
  have a : j.val = (next i).val ∨ i.val = (next j).val := a.imp (congrArg _) (congrArg _)
  have b : l.val = (next i).val ∨ i.val = (next l).val := b.imp (congrArg _) (congrArg _)
  have c : l.val = (next j).val ∨ j.val = (next l).val := c.imp (congrArg _) (congrArg _)
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> omega

/-- Pairwise neighbors in a ring of at least four: none, one bar, or two bars in a row. -/
theorem ring_clique (h : 4 ≤ n) {J : Fin n → Prop} (k : Clique (Ring n) J) :
    (∀ j, ¬ J j) ∨ (∃ i, ∀ j, J j ↔ j = i) ∨ ∃ i, ∀ j, J j ↔ j = i ∨ j = next i := by
  by_cases a : ∃ i, J i
  · obtain ⟨i,hi⟩ := a
    by_cases b : ∃ j, j ≠ i ∧ J j
    · obtain ⟨j,ne,hj⟩ := b
      have only : ∀ l, J l → l = i ∨ l = j := by
        intro l hl
        apply Classical.byContradiction
        intro no
        have n1 : l ≠ i := fun e => no (.inl e)
        have n2 : l ≠ j := fun e => no (.inr e)
        exact no_triangle h (k i j (Ne.symm ne) hi hj) (k i l (Ne.symm n1) hi hl)
          (k j l (Ne.symm n2) hj hl)
      refine .inr (.inr ?_)
      rcases k i j (Ne.symm ne) hi hj with e | e
      · subst e
        exact ⟨i,fun l => ⟨only l,fun h => h.elim (fun e => e ▸ hi) fun e => e ▸ hj⟩⟩
      · subst e
        exact ⟨j,fun l => ⟨fun h => (only l h).symm,
          fun h => h.elim (fun e => e ▸ hj) fun e => e ▸ hi⟩⟩
    · refine .inr (.inl ⟨i,fun j => ⟨fun hj => ?_,fun e => e ▸ hi⟩⟩)
      exact Classical.byContradiction fun ne => b ⟨j,ne,hj⟩
  · exact .inl fun j hj => a ⟨j,hj⟩

/-! ### The three kinds of legal cells -/

/-- The bar stands at an end. -/
def Span.End (x : Span) : Prop := x = .rest 0 ∨ x = .rest 2

/-- The bar rests halfway or moves between halfway and an end. -/
def Span.Mid (x : Span) : Prop := x = .rest 1 ∨ x = .move 0 ∨ x = .move 1

theorem end_inner {x : Span} (h : x.In) : x.End ↔ ¬ x.Inner := by
  cases x with
  | rest a =>
    have h : a ≤ 2 := h
    constructor
    · rintro (e | e) (k : a = 1) <;> cases e <;> omega
    · intro (k : ¬ a = 1)
      have : a = 0 ∨ a = 2 := by omega
      exact this.imp (congrArg _) (congrArg _)
  | move a => exact ⟨fun h => h.elim (fun e => nomatch e) fun e => (nomatch e),fun h => absurd trivial h⟩

theorem mid_inner {x : Span} (h : x.In) : x.Mid ↔ x.Inner := by
  cases x with
  | rest a =>
    constructor
    · rintro (e | e | e) <;> cases e; exact rfl
    · intro (k : a = 1); exact .inl (congrArg _ k)
  | move a =>
    have h : a ≤ 1 := h
    have : a = 0 ∨ a = 1 := by omega
    exact ⟨fun _ => trivial,fun _ => .inr (this.imp (congrArg _) (congrArg _))⟩

theorem Span.End.good {x : Span} (h : x.End) : x.In ∧ ¬ x.Inner := by
  rcases h with rfl | rfl
  · exact ⟨Nat.zero_le 2,fun h => by cases h⟩
  · exact ⟨Nat.le_refl 2,fun h => by cases h⟩

theorem Span.Mid.good {x : Span} (h : x.Mid) : x.In ∧ x.Inner := by
  rcases h with rfl | rfl | rfl
  · exact ⟨(by decide : 1 ≤ 2),rfl⟩
  · exact ⟨Nat.zero_le 1,trivial⟩
  · exact ⟨Nat.le_refl 1,trivial⟩

theorem Span.End.not_free {x : Span} (h : x.End) : ¬ x.Free := by
  rintro ⟨a,rfl⟩; exact h.elim (fun e => nomatch e) fun e => nomatch e

/-- In a ring of at least four bars a cell is legal exactly when all bars are at ends, or all but
one, or all but two bars in a row. -/
theorem ring_cell (h : 4 ≤ n) {c : Cell (Fin n)} : LegalCell (switches n) c ↔
    (∀ j, (c j).End) ∨ (∃ i, (c i).Mid ∧ ∀ j, j ≠ i → (c j).End) ∨
    ∃ i, (c i).Mid ∧ (c (next i)).Mid ∧ ∀ j, j ≠ i → j ≠ next i → (c j).End := by
  refine halfway_cell.trans ?_
  constructor
  · rintro ⟨b,k⟩
    rcases ring_clique h (J := fun i => (c i).Inner) k with a | ⟨i,a⟩ | ⟨i,a⟩
    · exact .inl fun j => (end_inner (b j)).2 (a j)
    · exact .inr (.inl ⟨i,(mid_inner (b i)).2 ((a i).2 rfl),
        fun j ne => (end_inner (b j)).2 fun h => ne ((a j).1 h)⟩)
    · exact .inr (.inr ⟨i,(mid_inner (b i)).2 ((a i).2 (.inl rfl)),
        (mid_inner (b _)).2 ((a _).2 (.inr rfl)),
        fun j ne ne' => (end_inner (b j)).2 fun h => ((a j).1 h).elim ne ne'⟩)
  · rintro (a | ⟨i,a,b⟩ | ⟨i,a,b,e⟩)
    · exact ⟨fun j => (a j).good.1,fun j _ _ hj _ => absurd hj (a j).good.2⟩
    · have inn : ∀ j, (c j).Inner → j = i := fun j hj =>
        Classical.byContradiction fun ne => (b j ne).good.2 hj
      refine ⟨fun j => ?_,fun j l ne hj hl => absurd ((inn j hj).trans (inn l hl).symm) ne⟩
      by_cases e : j = i
      · subst e; exact a.good.1
      · exact (b j e).good.1
    · have inn : ∀ j, (c j).Inner → j = i ∨ j = next i := fun j hj =>
        Classical.byContradiction fun ne =>
          (e j (fun h => ne (.inl h)) fun h => ne (.inr h)).good.2 hj
      refine ⟨fun j => ?_,fun j l ne hj hl => ?_⟩
      · by_cases e1 : j = i
        · subst e1; exact a.good.1
        · by_cases e2 : j = next i
          · subst e2; exact b.good.1
          · exact (e j e1 e2).good.1
      · rcases inn j hj with rfl | rfl <;> rcases inn l hl with rfl | rfl
        · exact absurd rfl ne
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd rfl ne

/-! ### How many poses, edges and squares -/

/-- The bar is free between 0 and 1 or between 1 and 2. -/
def Span.Mv (x : Span) : Prop := x = .move 0 ∨ x = .move 1

theorem count_mv : Count Span.Mv 2 := pair_count (by decide)
theorem count_end : Count Span.End 2 := pair_count (by decide)
theorem count_places : Count (fun v : Nat => v = 0 ∨ v = 2) 2 := pair_count (by decide)

theorem Span.Mv.mid {x : Span} (h : x.Mv) : x.Mid := .inr h
theorem Span.Mv.free {x : Span} (h : x.Mv) : x.Free := h.elim (fun e => ⟨_,e⟩) fun e => ⟨_,e⟩
theorem Span.Mid.free {x : Span} (h : x.Mid) : x.Free ↔ x.Mv := by
  constructor
  · rintro ⟨a,rfl⟩
    exact h.elim (fun e => nomatch e) id
  · exact Span.Mv.free

/-- The families below overlap nowhere, because the bars that are not at an end tell them apart. -/
theorem same_bar {J : Fin n → Prop} {i k : Fin n} (a : ∀ j, J j ↔ j = i) (b : ∀ j, J j ↔ j = k) :
    i = k := (b i).1 ((a i).2 rfl)

theorem one_two (h : 2 ≤ n) {J : Fin n → Prop} {i k : Fin n} (a : ∀ j, J j ↔ j = i)
    (b : ∀ j, J j ↔ j = k ∨ j = next k) : False :=
  next_ne h k (((a _).1 ((b _).2 (.inr rfl))).trans ((a _).1 ((b _).2 (.inl rfl))).symm)

theorem same_pair (h : 3 ≤ n) {J : Fin n → Prop} {i k : Fin n}
    (a : ∀ j, J j ↔ j = i ∨ j = next i) (b : ∀ j, J j ↔ j = k ∨ j = next k) : i = k := by
  rcases (b i).1 ((a i).2 (.inl rfl)) with e | e
  · exact e
  · rcases (a k).1 ((b k).2 (.inl rfl)) with e' | e'
    · exact e'.symm
    · exact (not_both h e e').elim

/-- The bars that are not at an end. -/
def away {α : Type} (Z : α → Prop) (f : Fin n → α) (j : Fin n) : Prop := ¬ Z (f j)

theorem away_one {α : Type} {Z X : α → Prop} {f : Fin n → α} {i : Fin n} (d : ∀ x, X x → ¬ Z x)
    (h : X (f i) ∧ ∀ j, j ≠ i → Z (f j)) : ∀ j, away Z f j ↔ j = i := fun j =>
  ⟨fun a => Classical.byContradiction fun ne => a (h.2 j ne),fun e => e ▸ d _ h.1⟩

theorem away_two {α : Type} {Z X Y : α → Prop} {f : Fin n → α} {i : Fin n} (d : ∀ x, X x → ¬ Z x)
    (d' : ∀ x, Y x → ¬ Z x)
    (h : X (f i) ∧ Y (f (next i)) ∧ ∀ j, j ≠ i → j ≠ next i → Z (f j)) :
    ∀ j, away Z f j ↔ j = i ∨ j = next i := fun j =>
  ⟨fun a => Classical.byContradiction fun ne => a (h.2.2 j (fun e => ne (.inl e)) fun e => ne (.inr e)),
    fun e => e.elim (fun e => e ▸ d _ h.1) fun e => e ▸ d' _ h.2.1⟩

theorem family_one {α : Type} {Z X : α → Prop} {a : Nat} (x : Count X a) (z : Count Z 2)
    (d : ∀ x, X x → ¬ Z x) :
    Count (fun f : Fin n → α => ∃ i, X (f i) ∧ ∀ j, j ≠ i → Z (f j)) (n*(a*2^(n-1))) :=
  Count.family (fun i => Count.except i x z) fun _ _ _ a b => same_bar (away_one d a) (away_one d b)

theorem family_two (h : 4 ≤ n) {α : Type} {Z X Y : α → Prop} {a b : Nat} (x : Count X a)
    (y : Count Y b) (z : Count Z 2) (d : ∀ x, X x → ¬ Z x) (d' : ∀ x, Y x → ¬ Z x) :
    Count (fun f : Fin n → α => ∃ i, X (f i) ∧ Y (f (next i)) ∧
      ∀ j, j ≠ i → j ≠ next i → Z (f j)) (n*(a*b*2^(n-2))) :=
  Count.family (fun i => Count.except_two (Ne.symm (next_ne (by omega) i)) x y z)
    fun _ _ _ a b => same_pair (by omega) (away_two d d' a) (away_two d d' b)

theorem rest_cell {M : Machine (Fin n)} {p : Fin n → Nat} :
    LegalCell M (fun i => .rest (p i)) ↔ M.Legal p :=
  ⟨fun h => h p fun _ => rfl,fun h q hq => (funext hq : q = p) ▸ h⟩

theorem ring_pose (h : 4 ≤ n) {p : Fin n → Nat} : (switches n).Legal p ↔
    (∀ j, p j = 0 ∨ p j = 2) ∨ (∃ i, p i = 1 ∧ ∀ j, j ≠ i → p j = 0 ∨ p j = 2) ∨
    ∃ i, p i = 1 ∧ p (next i) = 1 ∧ ∀ j, j ≠ i → j ≠ next i → p j = 0 ∨ p j = 2 := by
  have e : ∀ a, Span.End (.rest a) ↔ a = 0 ∨ a = 2 := fun a =>
    or_congr ⟨Span.rest.inj,congrArg _⟩ ⟨Span.rest.inj,congrArg _⟩
  have m : ∀ a, Span.Mid (.rest a) ↔ a = 1 := fun a =>
    ⟨fun h => h.elim Span.rest.inj fun h => h.elim (fun e => nomatch e) fun e => (nomatch e),
      fun h => .inl (congrArg _ h)⟩
  have := ring_cell h (c := fun i => .rest (p i))
  simp only [e, m] at this
  exact rest_cell.symm.trans this

theorem pose_count (h : 4 ≤ n) : Count (switches n).Legal (2^n + (n*(1*2^(n-1)) + n*(1*1*2^(n-2)))) := by
  have d : ∀ x : Nat, x = 1 → ¬ (x = 0 ∨ x = 2) := fun x h => by omega
  refine ((Count.all count_places).or ((family_one Count.one count_places d).or
    (family_two h Count.one Count.one count_places d d) ?_) ?_).congr fun p => (ring_pose h).symm
  · rintro p ⟨i,a⟩ ⟨k,b⟩
    exact one_two (by omega) (away_one (X := fun x : Nat => x = 1) d a)
      (away_two (X := fun x : Nat => x = 1) (Y := fun x : Nat => x = 1) d d b)
  · rintro p a (⟨i,b⟩ | ⟨i,b⟩)
    · exact d _ b.1 (a i)
    · exact d _ b.1 (a i)

theorem ring_edge (h : 4 ≤ n) {c : Cell (Fin n)} : Edge (switches n) c ↔
    (∃ i, (c i).Mv ∧ ∀ j, j ≠ i → (c j).End) ∨
    (∃ i, (c i).Mv ∧ c (next i) = .rest 1 ∧ ∀ j, j ≠ i → j ≠ next i → (c j).End) ∨
    ∃ i, c i = .rest 1 ∧ (c (next i)).Mv ∧ ∀ j, j ≠ i → j ≠ next i → (c j).End := by
  unfold Edge
  rw [ring_cell h, dim_one]
  constructor
  · rintro ⟨a | ⟨i,a,b⟩ | ⟨i,a,b,e⟩,l,hl⟩
    · exact absurd ((hl l).2 rfl) (a l).not_free
    · have : l = i := Classical.byContradiction fun ne => (b l ne).not_free ((hl l).2 rfl)
      subst this
      exact .inl ⟨l,a.free.1 ((hl l).2 rfl),b⟩
    · by_cases e1 : l = i
      · subst e1
        refine .inr (.inl ⟨l,a.free.1 ((hl l).2 rfl),?_,e⟩)
        rcases b with b | b
        · exact b
        · exact absurd ((hl _).1 (Span.Mv.free b)) (next_ne (by omega) l)
      · by_cases e2 : l = next i
        · subst e2
          refine .inr (.inr ⟨i,?_,b.free.1 ((hl _).2 rfl),e⟩)
          rcases a with a | a
          · exact a
          · exact absurd ((hl _).1 (Span.Mv.free a)).symm e1
        · exact absurd ((hl l).2 rfl) (e l e1 e2).not_free
  · have rest_free : ¬ (Span.rest 1).Free := fun ⟨_,h⟩ => nomatch h
    rintro (⟨i,a,b⟩ | ⟨i,a,b,e⟩ | ⟨i,a,b,e⟩)
    · refine ⟨.inr (.inl ⟨i,a.mid,b⟩),i,fun j => ⟨fun f => ?_,fun e => e ▸ a.free⟩⟩
      exact Classical.byContradiction fun ne => (b j ne).not_free f
    · refine ⟨.inr (.inr ⟨i,a.mid,.inl b,e⟩),i,fun j => ⟨fun f => ?_,fun e => e ▸ a.free⟩⟩
      refine Classical.byContradiction fun ne => ?_
      by_cases e2 : j = next i
      · subst e2; rw [b] at f; exact rest_free f
      · exact (e j ne e2).not_free f
    · refine ⟨.inr (.inr ⟨i,.inl a,b.mid,e⟩),next i,fun j => ⟨fun f => ?_,fun e => e ▸ b.free⟩⟩
      refine Classical.byContradiction fun ne => ?_
      by_cases e2 : j = i
      · subst e2; rw [a] at f; exact rest_free f
      · exact (e j e2 ne).not_free f

theorem ring_square (h : 4 ≤ n) {c : Cell (Fin n)} : Square (switches n) c ↔
    ∃ i, (c i).Mv ∧ (c (next i)).Mv ∧ ∀ j, j ≠ i → j ≠ next i → (c j).End := by
  unfold Square
  rw [ring_cell h, dim_two]
  constructor
  · rintro ⟨a | ⟨i,_,b⟩ | ⟨i,a,b,e⟩,l,k,ne,hl⟩
    · exact absurd ((hl l).2 (.inl rfl)) (a l).not_free
    · have at_i : ∀ x, x = l ∨ x = k → x = i := fun x hx =>
        Classical.byContradiction fun ne => (b x ne).not_free ((hl x).2 hx)
      exact absurd ((at_i l (.inl rfl)).trans (at_i k (.inr rfl)).symm) ne
    · have at_i : ∀ x, x = l ∨ x = k → x = i ∨ x = next i := fun x hx =>
        Classical.byContradiction fun ne => (e x (fun h => ne (.inl h)) fun h => ne (.inr h)).not_free
          ((hl x).2 hx)
      refine ⟨i,a.free.1 ((hl i).2 ?_),b.free.1 ((hl _).2 ?_),e⟩
      · rcases at_i l (.inl rfl) with e1 | e1
        · exact .inl e1.symm
        · rcases at_i k (.inr rfl) with e2 | e2
          · exact .inr e2.symm
          · exact absurd (e1.trans e2.symm) ne
      · rcases at_i l (.inl rfl) with e1 | e1
        · rcases at_i k (.inr rfl) with e2 | e2
          · exact absurd (e1.trans e2.symm) ne
          · exact .inr e2.symm
        · exact .inl e1.symm
  · rintro ⟨i,a,b,e⟩
    refine ⟨.inr (.inr ⟨i,a.mid,b.mid,e⟩),i,next i,Ne.symm (next_ne (by omega) i),fun j => ⟨fun f => ?_,?_⟩⟩
    · exact Classical.byContradiction fun ne =>
        (e j (fun h => ne (.inl h)) fun h => ne (.inr h)).not_free f
    · rintro (rfl | rfl)
      · exact a.free
      · exact b.free

theorem mv_end : ∀ x : Span, x.Mv → ¬ x.End := fun _ h k => k.not_free h.free
theorem rest_end : ∀ x : Span, x = .rest 1 → ¬ x.End := by
  rintro _ rfl (h | h) <;> cases h

theorem edge_count (h : 4 ≤ n) : Count (Edge (switches n))
    (n*(2*2^(n-1)) + (n*(2*1*2^(n-2)) + n*(1*2*2^(n-2)))) := by
  refine ((family_one count_mv count_end mv_end).or
    ((family_two h count_mv Count.one count_end mv_end rest_end).or
      (family_two h Count.one count_mv count_end rest_end mv_end) ?_) ?_).congr
    fun c => (ring_edge h).symm
  · rintro c ⟨i,a⟩ ⟨k,b⟩
    have e := same_pair (by omega) (away_two mv_end rest_end a) (away_two rest_end mv_end b)
    subst e
    obtain ⟨x,hx⟩ := a.1.free
    rw [b.1] at hx
    cases hx
  · rintro c ⟨i,a⟩ (⟨k,b⟩ | ⟨k,b⟩)
    · exact one_two (by omega) (away_one mv_end a) (away_two mv_end rest_end b)
    · exact one_two (by omega) (away_one mv_end a) (away_two rest_end mv_end b)

theorem square_count (h : 4 ≤ n) : Count (Square (switches n)) (n*(2*2*2^(n-2))) :=
  (family_two h count_mv count_mv count_end mv_end mv_end).congr fun _ => (ring_square h).symm

/-- **Counts for the ring.** -/
theorem ring_counts (h : 4 ≤ n) :
    Count (switches n).Legal (2^(n-2)*(4+3*n)) ∧
    Count (Edge (switches n)) (n*2^(n+1)) ∧ Count (Square (switches n)) (n*2^n) := by
  have e1 : 2^(n-1) = 2^(n-2)*2 := pow_drop (n := n-1) (by omega)
  have e0 : 2^n = 2^(n-2)*2*2 := by rw [pow_drop (n := n) (by omega), e1]
  have e2 : 2^(n+1) = 2^(n-2)*2*2*2 := by rw [Nat.pow_succ, e0]
  refine ⟨(pose_count h).size ?_,(edge_count h).size ?_,(square_count h).size ?_⟩
  · rw [e0, e1, Nat.mul_add, Nat.mul_left_comm (2^(n-2)) 3 n, Nat.mul_comm (2^(n-2)) n]
    generalize 2^(n-2) = x
    have : n*(1*(x*2)) = n*x*2 := by rw [Nat.one_mul, Nat.mul_assoc]
    rw [this, show 1*1*x = x by omega]
    omega
  · rw [e1, e2]
    generalize 2^(n-2) = x
    rw [← Nat.mul_add, ← Nat.mul_add]
    congr 1
    omega
  · rw [e0]
    generalize 2^(n-2) = x
    congr 1
    omega

theorem cast_two : ∀ k : Nat, ((2^k : Nat) : Int) = (2:Int)^k
  | 0 => rfl
  | k+1 => by rw [Nat.pow_succ, Int.pow_succ, ← cast_two k, Int.ofNat_mul]; rfl

/-- **The Euler characteristic**, and the genus that it gives. -/
theorem ring_euler (h : 4 ≤ n) {V E F : Nat} (v : Count (switches n).Legal V)
    (e : Count (Edge (switches n)) E) (f : Count (Square (switches n)) F) :
    (V:Int) - E + F = 2^(n-2) * (4 - n) ∧
    (V:Int) - E + F = 2 - 2 * (1 + (n-4) * 2^(n-3)) := by
  obtain ⟨v',e',f'⟩ := ring_counts h
  rw [v.unique v', e.unique e', f.unique f']
  have e1 : 2^(n-2) = 2^(n-3)*2 := pow_drop (n := n-2) (by omega)
  have e0 : 2^n = 2^(n-3)*2*2*2 := by
    rw [pow_drop (n := n) (by omega), pow_drop (n := n-1) (by omega)]
    exact congrArg (fun x => x*2*2) e1
  have e2 : 2^(n+1) = 2^(n-3)*2*2*2*2 := by rw [Nat.pow_succ, e0]
  have c : ((2:Int)^(n-3)) = ((2^(n-3) : Nat) : Int) := (cast_two _).symm
  have c' : ((2:Int)^(n-2)) = ((2^(n-2) : Nat) : Int) := (cast_two _).symm
  rw [c, c', e2, e0, e1]
  generalize 2^(n-3) = x
  obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4,by omega⟩
  have a1 : x*2*(4+3*(k+4)) = 32*x + 6*(k*x) := by
    rw [Nat.mul_comm k x, Nat.mul_assoc, Nat.mul_left_comm 6 x k, Nat.mul_comm 32 x, ← Nat.mul_add]
    congr 1; omega
  have a2 : (k+4)*(x*2*2*2*2) = 64*x + 16*(k*x) := by
    rw [Nat.add_mul, show x*2*2*2*2 = 16*x by omega, Nat.mul_left_comm k 16 x]; omega
  have a3 : (k+4)*(x*2*2*2) = 32*x + 8*(k*x) := by
    rw [Nat.add_mul, show x*2*2*2 = 8*x by omega, Nat.mul_left_comm k 8 x]; omega
  have a4 : ((x*2 : Nat) : Int) * (4 - ((k+4 : Nat) : Int)) = -(2*((k*x : Nat) : Int)) := by
    have : (4 - ((k+4 : Nat) : Int)) = -(k:Int) := by omega
    rw [this, Int.mul_neg, ← Int.ofNat_mul, Nat.mul_right_comm, Nat.mul_comm x k]; omega
  have a5 : (((k+4 : Nat) : Int) - 4) * (x:Int) = ((k*x : Nat) : Int) := by
    have : (((k+4 : Nat) : Int) - 4) = (k:Int) := by omega
    rw [this, Int.ofNat_mul]
  rw [a1, a2, a3, a4, a5]
  generalize k*x = y
  constructor <;> omega

end

/-! ## The cycle around a pose of the ring -/

section
variable {n : Nat} {p : Fin n → Nat}

theorem has_end {a v : Nat} (ha : a ≤ 1) (hv : v = 0 ∨ v = 2) : (Span.move a).Has v ↔ a = v/2 := by
  show (v = a ∨ v = a+1) ↔ _
  omega

theorem legal_edge (lp : (switches n).Legal p) {x : Fin n × Nat} :
    LegalCell (switches n) (edgeAt p x) ↔ x.2 ≤ 1 ∧ ∀ l, l ≠ x.1 → p l = 1 → Ring n x.1 l := by
  have fx : edgeAt p x x.1 = .move x.2 := free_edge.2 rfl
  have lp := halfway_legal.1 lp
  refine halfway_cell.trans ?_
  constructor
  · rintro ⟨a,b⟩
    refine ⟨by have := a x.1; rwa [fx] at this,fun l ne h => b _ _ (Ne.symm ne) ?_ ?_⟩
    · rw [fx]; trivial
    · rw [rest_edge ne]; exact h
  · rintro ⟨a,b⟩
    constructor
    · intro l
      by_cases e : l = x.1
      · subst e; rw [fx]; exact a
      · rw [rest_edge e]; exact lp.1 l
    · intro i j ne hi hj
      by_cases e : i = x.1
      · subst e
        rw [rest_edge (Ne.symm ne)] at hj
        exact b j (Ne.symm ne) hj
      · rw [rest_edge e] at hi
        by_cases e' : j = x.1
        · subst e'; exact (b i e hi).symm
        · rw [rest_edge e'] at hj; exact lp.2 i j ne hi hj

theorem legal_square (lp : (switches n).Legal p) {x y : Fin n × Nat} (ne : x.1 ≠ y.1)
    (hx : LegalCell (switches n) (edgeAt p x)) (hy : LegalCell (switches n) (edgeAt p y)) :
    LegalCell (switches n) (squareAt p x y) ↔ Ring n x.1 y.1 := by
  have fx : squareAt p x y x.1 = .move x.2 := (free_square ne).2 (.inl rfl)
  have fy : squareAt p x y y.1 = .move y.2 := (free_square ne).2 (.inr rfl)
  have hx := (legal_edge lp).1 hx
  have hy := (legal_edge lp).1 hy
  have lp := halfway_legal.1 lp
  refine halfway_cell.trans ?_
  constructor
  · rintro ⟨_,b⟩
    exact b _ _ ne (by rw [fx]; trivial) (by rw [fy]; trivial)
  · intro r
    constructor
    · intro l
      by_cases e : l = x.1
      · subst e; rw [fx]; exact hx.1
      · by_cases e' : l = y.1
        · subst e'; rw [fy]; exact hy.1
        · rw [rest_square e e']; exact lp.1 l
    · have key : ∀ i j, i ≠ j → (squareAt p x y i).Inner → (squareAt p x y j).Inner →
          (i = x.1 ∨ i = y.1) → Ring n i j := by
        rintro i j ne hi hj (rfl | rfl)
        · by_cases e : j = y.1
          · rw [e]; exact r
          · rw [rest_square (Ne.symm ne) e] at hj
            exact hx.2 j (Ne.symm ne) hj
        · by_cases e : j = x.1
          · rw [e]; exact r.symm
          · rw [rest_square e (Ne.symm ne)] at hj
            exact hy.2 j (Ne.symm ne) hj
      intro i j ne hi hj
      by_cases a : i = x.1 ∨ i = y.1
      · exact key i j ne hi hj a
      · by_cases b : j = x.1 ∨ j = y.1
        · exact (key j i (Ne.symm ne) hj hi b).symm
        · rw [rest_square (fun e => a (.inl e)) fun e => a (.inr e)] at hi
          rw [rest_square (fun e => b (.inl e)) fun e => b (.inr e)] at hj
          exact lp.2 i j ne hi hj

/-- Four things in a cycle, where only the opposite ones do not go together. -/
theorem diamond {R : Nat → Nat → Prop} (sym : ∀ s t, R s t → R t s) (irr : ∀ s, ¬ R s s)
    (h02 : ¬ R 0 2) (h13 : ¬ R 1 3) (h01 : R 0 1) (h12 : R 1 2) (h23 : R 2 3) (h30 : R 3 0) :
    ∀ s t, s < 4 → t < 4 → (R s t ↔ t = (s+1) % 4 ∨ s = (t+1) % 4) := by
  have yes : ∀ {a b : Prop}, a → b → (a ↔ b) := fun x y => ⟨fun _ => y,fun _ => x⟩
  have no : ∀ {a b : Prop}, ¬ a → ¬ b → (a ↔ b) := fun x y =>
    ⟨fun h => absurd h x,fun h => absurd h y⟩
  intro s t hs ht
  match s, t, hs, ht with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ => exact no (irr _) (by decide)
  | 0, 1, _, _ => exact yes h01 (by decide)
  | 1, 0, _, _ => exact yes (sym _ _ h01) (by decide)
  | 1, 2, _, _ => exact yes h12 (by decide)
  | 2, 1, _, _ => exact yes (sym _ _ h12) (by decide)
  | 2, 3, _, _ => exact yes h23 (by decide)
  | 3, 2, _, _ => exact yes (sym _ _ h23) (by decide)
  | 3, 0, _, _ => exact yes h30 (by decide)
  | 0, 3, _, _ => exact yes (sym _ _ h30) (by decide)
  | 0, 2, _, _ => exact no h02 (by decide)
  | 2, 0, _, _ => exact no (fun h => h02 (sym _ _ h)) (by decide)
  | 1, 3, _, _ => exact no h13 (by decide)
  | 3, 1, _, _ => exact no (fun h => h13 (sym _ _ h)) (by decide)

/-- `cycle_of_moves` for the ring. Two moves span a legal square exactly when their bars are
neighbors. -/
theorem ring_cycle (h : 2 ≤ n) (lp : (switches n).Legal p) (m : Nat → Fin n × Nat) {k : Nat}
    (hk : 3 ≤ k) (inj : ∀ a b, a < k → b < k → m a = m b → a = b)
    (edges : ∀ x, ((Span.move x.2).Has (p x.1) ∧ LegalCell (switches n) (edgeAt p x)) ↔
      ∃ t, t < k ∧ m t = x)
    (squares : ∀ s t, s < k → t < k → (Ring n (m s).1 (m t).1 ↔ t = (s+1) % k ∨ s = (t+1) % k)) :
    OneCycle (switches n) p := by
  refine cycle_of_moves m hk inj edges fun s t hs ht => Iff.trans ?_ (squares s t hs ht)
  have a := ((edges _).2 ⟨s,hs,rfl⟩).2
  have b := ((edges _).2 ⟨t,ht,rfl⟩).2
  exact ⟨fun h => (legal_square lp h.1 a b).1 h.2,
    fun r => ⟨ring_ne h r,(legal_square lp (ring_ne h r) a b).2 r⟩⟩

/-- A cycle of four moves. -/
def four (x0 x1 x2 x3 : Fin n × Nat) : Nat → Fin n × Nat
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => x3

theorem four_cycle (h : 2 ≤ n) (lp : (switches n).Legal p) (x0 x1 x2 x3 : Fin n × Nat)
    (edges : ∀ x, ((Span.move x.2).Has (p x.1) ∧ LegalCell (switches n) (edgeAt p x)) ↔
      (x0 = x ∨ x1 = x ∨ x2 = x ∨ x3 = x))
    (n02 : x0 ≠ x2) (n13 : x1 ≠ x3) (r02 : ¬ Ring n x0.1 x2.1) (r13 : ¬ Ring n x1.1 x3.1)
    (r01 : Ring n x0.1 x1.1) (r12 : Ring n x1.1 x2.1) (r23 : Ring n x2.1 x3.1)
    (r30 : Ring n x3.1 x0.1) : OneCycle (switches n) p := by
  have cyc := diamond (R := fun s t => Ring n (four x0 x1 x2 x3 s).1 (four x0 x1 x2 x3 t).1)
    (fun _ _ => Ring.symm) (fun s r => ring_ne h r rfl) r02 r13 r01 r12 r23 r30
  refine ring_cycle h lp (four x0 x1 x2 x3) (k := 4) (by decide) ?_ ?_ cyc
  · intro a b ha hb e
    apply Classical.byContradiction
    intro ne
    have no : ¬ Ring n (four x0 x1 x2 x3 a).1 (four x0 x1 x2 x3 b).1 := fun r =>
      ring_ne h r (by rw [e])
    have no : ¬ (b = (a+1) % 4 ∨ a = (b+1) % 4) := fun k => no ((cyc a b ha hb).2 k)
    have : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by omega
    rcases this with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact n02 e
    · exact n02 e.symm
    · exact n13 e
    · exact n13 e.symm
  · intro x
    rw [edges x]
    constructor
    · rintro (e | e | e | e)
      · exact ⟨0,by decide,e⟩
      · exact ⟨1,by decide,e⟩
      · exact ⟨2,by decide,e⟩
      · exact ⟨3,by decide,e⟩
    · rintro ⟨t,ht,e⟩
      match t, ht, e with
      | 0, _, e => exact .inl e
      | 1, _, e => exact .inr (.inl e)
      | 2, _, e => exact .inr (.inr (.inl e))
      | 3, _, e => exact .inr (.inr (.inr e))

/-- **Around every legal pose of the ring there is one cycle.** It has `n` edges if no bar is
halfway, and four edges otherwise. -/
theorem ring_around (h : 4 ≤ n) (lp : (switches n).Legal p) : OneCycle (switches n) p := by
  have has1 : ∀ {a v : Nat}, v = 1 → a ≤ 1 → (Span.move a).Has v := fun {a v} e ha => by
    show v = a ∨ v = a+1
    omega
  rcases (ring_pose h).1 lp with q | ⟨i,hi,q⟩ | ⟨i,hi,hk,q⟩
  · have hn : 0 < n := by omega
    have at_t : ∀ t, t < n → (⟨t % n,Nat.mod_lt _ hn⟩ : Fin n).val = t := fun t ht => Nat.mod_eq_of_lt ht
    refine ring_cycle (by omega) lp
      (fun t => (⟨t % n,Nat.mod_lt _ hn⟩,p ⟨t % n,Nat.mod_lt _ hn⟩ / 2)) (k := n) (by omega) ?_ ?_ ?_
    · intro a b ha hb e
      have := congrArg Fin.val (Prod.mk.inj e).1
      rwa [at_t a ha, at_t b hb] at this
    · rintro ⟨j,a⟩
      rw [legal_edge lp]
      constructor
      · rintro ⟨u,v,_⟩
        refine ⟨j.val,j.isLt,?_⟩
        have e : (⟨j.val % n,Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext (at_t _ j.isLt)
        show ((⟨j.val % n,Nat.mod_lt _ hn⟩ : Fin n),p ⟨j.val % n,Nat.mod_lt _ hn⟩ / 2) = (j,a)
        rw [e]; exact congrArg (Prod.mk j) ((has_end v (q j)).1 u).symm
      · rintro ⟨t,_,e⟩
        have e1 := (Prod.mk.inj e).1
        have e2 := (Prod.mk.inj e).2
        rw [e1] at e2
        subst e2
        have v : p j / 2 ≤ 1 := by have := q j; omega
        exact ⟨(has_end v (q j)).2 rfl,v,fun l _ hl => by have := q l; omega⟩
    · intro s t hs ht
      have e : ∀ {a b}, a < n → b < n → ((⟨b % n,Nat.mod_lt _ hn⟩ : Fin n) =
          next ⟨a % n,Nat.mod_lt _ hn⟩ ↔ b = (a+1) % n) := by
        intro a b ha hb
        rw [Fin.ext_iff, at_t b hb]
        show b = (a % n + 1) % n ↔ _
        rw [Nat.mod_eq_of_lt ha]
      exact or_congr (e hs ht) (e ht hs)
  · have ne1 : next i ≠ i := next_ne (by omega) i
    have ne2 : prev i ≠ i := fun e => ne1 (by rw [← e, next_prev, e])
    have rp : Ring n i (prev i) := .inr (next_prev i).symm
    have rn : Ring n i (next i) := .inl rfl
    have ne3 : next i ≠ prev i := fun e =>
      not_both (i := i) (j := next i) (by omega) rfl (by rw [e, next_prev])
    have v1 : p (next i) / 2 ≤ 1 := by have := q _ ne1; omega
    have v2 : p (prev i) / 2 ≤ 1 := by have := q _ ne2; omega
    refine four_cycle (by omega) lp (i,0) (next i,p (next i)/2) (i,1) (prev i,p (prev i)/2) ?_
      (fun e => nomatch (Prod.mk.inj e).2)
      (fun e => ne3 (Prod.mk.inj e).1)
      (fun r => ring_ne (by omega) r rfl) (fun r => no_triangle h rn rp r) rn rn.symm rp rp.symm
    rintro ⟨j,a⟩
    rw [legal_edge lp]
    constructor
    · rintro ⟨u,v,w⟩
      have v : a ≤ 1 := v
      by_cases e : j = i
      · subst e
        have : a = 0 ∨ a = 1 := by omega
        rcases this with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr (.inl rfl))
      · have u := (has_end v (q j e)).1 u
        rcases w i (Ne.symm e) hi with r | r
        · have r := next_eq.1 r
          subst r; subst u; exact .inr (.inr (.inr rfl))
        · have r : j = next i := r
          subst r; subst u; exact .inr (.inl rfl)
    · have only : ∀ l, p l = 1 → l = i := fun l hl => Classical.byContradiction fun ne => by
        have := q l ne; omega
      rintro (e | e | e | e) <;> cases e
      · exact ⟨has1 hi (Nat.zero_le 1),Nat.zero_le 1,fun l ne hl => absurd (only l hl) ne⟩
      · exact ⟨(has_end v1 (q _ ne1)).2 rfl,v1,fun l _ hl => by rw [only l hl]; exact rn.symm⟩
      · exact ⟨has1 hi (Nat.le_refl 1),Nat.le_refl 1,fun l ne hl => absurd (only l hl) ne⟩
      · exact ⟨(has_end v2 (q _ ne2)).2 rfl,v2,fun l _ hl => by rw [only l hl]; exact rp.symm⟩
  · have ne1 : next i ≠ i := next_ne (by omega) i
    have rn : Ring n i (next i) := .inl rfl
    refine four_cycle (by omega) lp (i,0) (next i,0) (i,1) (next i,1) ?_
      (fun e => nomatch (Prod.mk.inj e).2) (fun e => nomatch (Prod.mk.inj e).2)
      (fun r => ring_ne (by omega) r rfl) (fun r => ring_ne (by omega) r rfl) rn rn.symm rn rn.symm
    rintro ⟨j,a⟩
    rw [legal_edge lp]
    constructor
    · rintro ⟨u,v,w⟩
      have v : a ≤ 1 := v
      have v' : a = 0 ∨ a = 1 := by omega
      by_cases e : j = i
      · subst e
        rcases v' with rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr (.inl rfl))
      · by_cases e' : j = next i
        · subst e'
          rcases v' with rfl | rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr (.inr rfl))
        · exact (no_triangle h (w i (Ne.symm e) hi) (w _ (Ne.symm e') hk) rn).elim
    · have only : ∀ l, p l = 1 → l = i ∨ l = next i := fun l hl => Classical.byContradiction fun ne => by
        have := q l (fun e => ne (.inl e)) fun e => ne (.inr e); omega
      have a1 : ∀ l, l ≠ i → p l = 1 → Ring n i l := fun l ne hl =>
        (only l hl).elim (fun e => absurd e ne) fun e => e ▸ rn
      have a2 : ∀ l, l ≠ next i → p l = 1 → Ring n (next i) l := fun l ne hl =>
        (only l hl).elim (fun e => e ▸ rn.symm) fun e => absurd e ne
      rintro (e | e | e | e) <;> cases e
      · exact ⟨has1 hi (Nat.zero_le 1),Nat.zero_le 1,a1⟩
      · exact ⟨has1 hk (Nat.zero_le 1),Nat.zero_le 1,a2⟩
      · exact ⟨has1 hi (Nat.le_refl 1),Nat.le_refl 1,a1⟩
      · exact ⟨has1 hk (Nat.le_refl 1),Nat.le_refl 1,a2⟩

end

/-! ## The orientation of the ring -/

section
variable {n : Nat} {p q r : Fin n → Nat} {s t : Cell (Fin n)}

/-- 1 if the bar rests at 2 or stands at the upper end of its span, and 0 otherwise. -/
def Span.up : Span → Nat → Nat
  | .rest a, _ => if a = 2 then 1 else 0
  | .move a, v => if v = a+1 then 1 else 0

/-- How many bars rest at 2 or stand at the upper end of their span, at the corner `p` of `s`. -/
def ups (s : Cell (Fin n)) (p : Fin n → Nat) : Nat := total n fun j => (s j).up (p j)

/-- **The orientation.** The two free bars of a legal square are a bar `i` and the next one. At a
corner where `ups` is even the way around the square leaves along bar `i`. At the other corners
it leaves along the next bar. -/
def turn (s : Cell (Fin n)) (p q : Fin n → Nat) : Prop :=
  Corner p s ∧ Corner q s ∧ ∃ i, (s i).Free ∧ (s (next i)).Free ∧
    Slide (if ups s p % 2 = 0 then i else next i) p q

theorem slide_free {i : Fin n} (a : Slide i p q) (hp : Corner p s) (hq : Corner q s) :
    ∃ a, s i = .move a ∧ (p i = a ∨ p i = a+1) ∧ (q i = a ∨ q i = a+1) := by
  have u := hp i; have v := hq i; have w := a.one
  revert u v
  cases s i with
  | rest b =>
    intro u v
    have u : p i = b := u
    have v : q i = b := v
    omega
  | move b => exact fun u v => ⟨b,rfl,u,v⟩

theorem slide_parity {i : Fin n} (a : Slide i p q) (hp : Corner p s) (hq : Corner q s) :
    ups s q % 2 = (ups s p + 1) % 2 := by
  obtain ⟨b,e,u,v⟩ := slide_free a hp hq
  have w := a.one
  have c := total_change (n := n) (f := fun j => (s j).up (p j)) (g := fun j => (s j).up (q j)) i
    fun l ne => by show (s l).up (p l) = (s l).up (q l); rw [a.rest l ne]
  have c : ups s p + (s i).up (q i) = ups s q + (s i).up (p i) := c
  rw [e] at c
  have c : ups s p + (if q i = b+1 then 1 else 0) = ups s q + (if p i = b+1 then 1 else 0) := c
  rcases u with u | u <;> rcases v with v | v
  · omega
  · rw [if_pos v, if_neg (by omega)] at c; omega
  · rw [if_neg (by omega), if_pos u] at c; omega
  · omega

theorem slide_exists {i : Fin n} (f : (s i).Free) (hp : Corner p s) : ∃ q, Corner q s ∧ Slide i p q := by
  obtain ⟨a,e⟩ := f
  have h := hp i
  rw [e] at h
  have h : p i = a ∨ p i = a+1 := h
  refine ⟨put p i (2*a+1-p i),?_,?_,fun j ne => put_off ne⟩
  · intro j
    by_cases c : j = i
    · subst c
      rw [e, put_at]
      show 2*a+1-p j = a ∨ 2*a+1-p j = a+1
      omega
    · rw [put_off c]; exact hp j
  · rw [put_at]; omega

theorem mv_has {x : Span} {v : Nat} (h : x.Has v) (m : x.Mv ∨ x.End) (e : v = 0 ∨ v = 2) :
    x.up v = v/2 := by
  rcases e with rfl | rfl <;> rcases m with (rfl | rfl) | (rfl | rfl) <;>
    first | rfl | (exfalso; revert h; show ¬ (_ = _ ∨ _ = _); omega) |
      (exfalso; revert h; show ¬ (_ = _); omega)

theorem mv_diff {x y : Span} {v : Nat} (hx : x.Has v) (hy : y.Has v) (mx : x.Mv) (my : y.Mv)
    (ne : x ≠ y) : x.up v + y.up v = 1 := by
  have key : ∀ v, (Span.move 0).Has v → (Span.move 1).Has v → v = 1 := by
    intro v a b
    have a : v = 0 ∨ v = 1 := a
    have b : v = 1 ∨ v = 2 := b
    omega
  rcases mx with rfl | rfl <;> rcases my with rfl | rfl
  · exact absurd rfl ne
  · rw [key v hx hy]; rfl
  · rw [key v hy hx]; rfl
  · exact absurd rfl ne

/-- What is known about a legal square whose free bars are `i` and the next bar. -/
structure First (s : Cell (Fin n)) (i : Fin n) : Prop where
  one : (s i).Mv
  two : (s (next i)).Mv
  rest : ∀ j, j ≠ i → j ≠ next i → (s j).End

theorem First.has {i : Fin n} (f : First s i) (j : Fin n) : (s j).Mv ∨ (s j).End := by
  by_cases a : j = i
  · subst a; exact .inl f.one
  · by_cases b : j = next i
    · subst b; exact .inl f.two
    · exact .inr (f.rest j a b)

theorem First.free {i j : Fin n} (f : First s i) (h : (s j).Free) : j = i ∨ j = next i :=
  Classical.byContradiction fun ne =>
    (f.rest j (fun e => ne (.inl e)) fun e => ne (.inr e)).not_free h

/-- A bar that is not free stands the same at all corners. -/
theorem corner_end {j : Fin n} (e : (s j).End) (hp : Corner p s) :
    s j = .rest (p j) ∧ (p j = 0 ∨ p j = 2) := by
  have h := hp j
  revert h
  rcases e with e | e <;> rw [e] <;> intro h <;> have h : p j = _ := h
  · exact ⟨by rw [h],.inl h⟩
  · exact ⟨by rw [h],.inr h⟩

theorem turn_iff (h : 4 ≤ n) {i : Fin n} (f : First s i) (hp : Corner p s) (hq : Corner q s) :
    turn s p q ↔ Slide (if ups s p % 2 = 0 then i else next i) p q := by
  constructor
  · rintro ⟨_,_,k,a,b,c⟩
    have : k = i := by
      rcases f.free a with e | e
      · exact e
      · rcases f.free b with e' | e'
        · exact (not_both (by omega) e e'.symm).elim
        · exact next_inj e'
    rwa [this] at c
  · exact fun c => ⟨hp,hq,i,f.one.free,f.two.free,c⟩

/-- Two corners of a square agree when both free bars stand the same. -/
theorem corner_ext {i : Fin n} (f : First s i) (hp : Corner p s) (hq : Corner q s)
    (a : p i = q i) (b : p (next i) = q (next i)) : p = q := by
  funext l
  by_cases e : l = i
  · rw [e]; exact a
  · by_cases e' : l = next i
    · rw [e']; exact b
    · have u := (corner_end (f.rest l e e') hp).1
      have v := (corner_end (f.rest l e e') hq).1
      exact Span.rest.inj (u.symm.trans v)

theorem two_values {x a b c : Nat} (ha : a = x ∨ a = x+1) (hb : b = x ∨ b = x+1)
    (hc : c = x ∨ c = x+1) (ab : b = a+1 ∨ a = b+1) (ne : c ≠ a) : c = b := by omega

theorem step_ne {a b : Nat} (h : b = a+1 ∨ a = b+1) : b ≠ a := by omega

theorem slide_unique {j : Fin n} (hp : Corner p s) (hq : Corner q s) (hr : Corner r s)
    (u : Slide j p q) (v : Slide j p r) : q = r := by
  funext l
  by_cases e : l = j
  · subst e
    obtain ⟨z,ez,k1,k2⟩ := slide_free u hp hq
    obtain ⟨w,ew,_,k3⟩ := slide_free v hp hr
    rw [ez] at ew
    rw [← Span.move.inj ew] at k3
    exact (two_values k1 k2 k3 u.one (step_ne v.one)).symm
  · rw [u.rest l e, v.rest l e]

theorem turn_around (h : 4 ≤ n) {i : Fin n} (f : First s i) : Around (turn s) s := by
  have ne : next i ≠ i := next_ne (by omega) i
  have start : ∃ a, Corner a s ∧ ups s a % 2 = 0 := by
    obtain ⟨a,ha⟩ := corner_some s
    by_cases e : ups s a % 2 = 0
    · exact ⟨a,ha,e⟩
    · obtain ⟨b,hb,sl⟩ := slide_exists f.one.free ha
      have := slide_parity sl ha hb
      exact ⟨b,hb,by omega⟩
  obtain ⟨a,ha,pa⟩ := start
  obtain ⟨b,hb,ab⟩ := slide_exists f.one.free ha
  obtain ⟨c,hc,bc⟩ := slide_exists f.two.free hb
  obtain ⟨d,hd,cd⟩ := slide_exists f.one.free hc
  have pb := slide_parity ab ha hb
  have pc := slide_parity bc hb hc
  have pd := slide_parity cd hc hd
  have pb : ¬ ups s b % 2 = 0 := by omega
  have pc : ups s c % 2 = 0 := by omega
  have pd : ¬ ups s d % 2 = 0 := by omega
  obtain ⟨x,hx⟩ := f.one.free
  obtain ⟨y,hy⟩ := f.two.free
  have at1 : ∀ p, Corner p s → p i = x ∨ p i = x+1 := fun p hp => by
    have := hp i; rw [hx] at this; exact this
  have at2 : ∀ p, Corner p s → p (next i) = y ∨ p (next i) = y+1 := fun p hp => by
    have := hp (next i); rw [hy] at this; exact this
  have ab2 := ab.rest _ ne
  have bc2 := bc.rest _ (Ne.symm ne)
  have cd2 := cd.rest _ ne
  have b1 : b i ≠ a i := step_ne ab.one
  have d1 : d i = a i :=
    two_values (at1 b hb) (at1 a ha) (at1 d hd) ab.one.symm (by rw [← bc2]; exact step_ne cd.one)
  have ac := bc.one
  rw [ab2] at ac
  have da : Slide (next i) d a := by
    refine ⟨by rw [cd2]; exact ac.symm,fun j nj => ?_⟩
    by_cases e : j = i
    · rw [e, d1]
    · have u := (corner_end (f.rest j e nj) hd).1
      have v := (corner_end (f.rest j e nj) ha).1
      exact Span.rest.inj (v.symm.trans u)
  have corners : ∀ p, Corner p s ↔ p = a ∨ p = b ∨ p = c ∨ p = d := by
    intro p
    constructor
    · intro hp
      have q1 : p i ≠ a i → p i = b i := two_values (at1 a ha) (at1 b hb) (at1 p hp) ab.one
      have q2 : p (next i) ≠ a (next i) → p (next i) = c (next i) :=
        two_values (at2 a ha) (at2 c hc) (at2 p hp) ac
      by_cases u : p i = a i
      · by_cases v : p (next i) = a (next i)
        · exact .inl (corner_ext f hp ha u v)
        · exact .inr (.inr (.inr (corner_ext f hp hd (u.trans d1.symm) ((q2 v).trans cd2.symm))))
      · by_cases v : p (next i) = a (next i)
        · exact .inr (.inl (corner_ext f hp hb (q1 u) (v.trans ab2.symm)))
        · exact .inr (.inr (.inl (corner_ext f hp hc ((q1 u).trans bc2.symm) (q2 v))))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  refine ⟨a,b,c,d,?_,corners,⟨_,ab⟩,⟨_,bc⟩,⟨_,cd⟩,⟨_,da⟩,?_⟩
  · have n1 : a ≠ b := fun e => b1 (congrFun e i).symm
    have n2 : a ≠ c := fun e => b1 (bc2.symm.trans (congrFun e i).symm)
    have n3 : a ≠ d := fun e => step_ne ac (cd2.symm.trans (congrFun e _).symm)
    have n4 : b ≠ c := fun e => step_ne bc.one (congrFun e _).symm
    have n5 : b ≠ d := fun e => b1 ((congrFun e i).trans d1)
    have n6 : c ≠ d := fun e => step_ne cd.one (congrFun e _).symm
    simp [n1, n2, n3, n4, n5, n6]
  · intro p q
    have ga : Slide (if ups s a % 2 = 0 then i else next i) a b := by rw [if_pos pa]; exact ab
    have gb : Slide (if ups s b % 2 = 0 then i else next i) b c := by rw [if_neg pb]; exact bc
    have gc : Slide (if ups s c % 2 = 0 then i else next i) c d := by rw [if_pos pc]; exact cd
    have gd : Slide (if ups s d % 2 = 0 then i else next i) d a := by rw [if_neg pd]; exact da
    constructor
    · intro g
      have hp := g.1
      have hq := g.2.1
      have g := (turn_iff h f hp hq).1 g
      rcases (corners p).1 hp with e | e | e | e <;> subst e
      · exact .inl ⟨rfl,slide_unique hp hq hb g ga⟩
      · exact .inr (.inl ⟨rfl,slide_unique hp hq hc g gb⟩)
      · exact .inr (.inr (.inl ⟨rfl,slide_unique hp hq hd g gc⟩))
      · exact .inr (.inr (.inr ⟨rfl,slide_unique hp hq ha g gd⟩))
    · rintro (⟨e,e'⟩ | ⟨e,e'⟩ | ⟨e,e'⟩ | ⟨e,e'⟩) <;> rw [e, e']
      · exact (turn_iff h f ha hb).2 ga
      · exact (turn_iff h f hb hc).2 gb
      · exact (turn_iff h f hc hd).2 gc
      · exact (turn_iff h f hd ha).2 gd

/-- Two squares whose free bars share only one bar. -/
theorem ups_same {j : Fin n} (ms : ∀ l, (s l).Mv ∨ (s l).End) (mt : ∀ l, (t l).Mv ∨ (t l).End)
    (hs : Corner p s) (ht : Corner p t) (e : s j = t j)
    (off : ∀ l, l ≠ j → (s l).End ∨ (t l).End) : ups s p = ups t p := by
  unfold ups
  congr 1
  funext l
  by_cases c : l = j
  · subst c; rw [e]
  · have v : p l = 0 ∨ p l = 2 := (off l c).elim (fun e => (corner_end e hs).2) fun e =>
      (corner_end e ht).2
    rw [mv_has (hs l) (ms l) v, mv_has (ht l) (mt l) v]

/-- Two different squares with the same free bars and the same side. -/
theorem ups_other {i j m : Fin n} (fs : First s i) (ft : First t i) (hs : Corner p s)
    (ht : Corner p t) (ne : s ≠ t) (e : s j = t j) (c : (j = i ∧ m = next i) ∨ (j = next i ∧ m = i)) :
    ups t p % 2 = (ups s p + 1) % 2 := by
  have same : ∀ l, l ≠ m → s l = t l := by
    intro l nl
    by_cases k : l = j
    · rw [k, e]
    · have : l ≠ i ∧ l ≠ next i := by
        rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨k,nl⟩
        · exact ⟨nl,k⟩
      rw [(corner_end (fs.rest l this.1 this.2) hs).1, (corner_end (ft.rest l this.1 this.2) ht).1]
  have diff : s m ≠ t m := fun em => ne (funext fun l => by
    by_cases k : l = m
    · rw [k, em]
    · exact same l k)
  have mm : (s m).Mv ∧ (t m).Mv := by
    rcases c with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact ⟨fs.two,ft.two⟩
    · exact ⟨fs.one,ft.one⟩
  have u := mv_diff (hs m) (ht m) mm.1 mm.2 diff
  have v := total_change (n := n) (f := fun l => (s l).up (p l)) (g := fun l => (t l).up (p l)) m
    fun l nl => by show (s l).up (p l) = (t l).up (p l); rw [same l nl]
  have v : ups s p + (t m).up (p m) = ups t p + (s m).up (p m) := v
  omega

/-- **The ring of switches is oriented by `turn`.** -/
theorem ring_orientation (h : 4 ≤ n) : Orientation (switches n) turn := by
  have first : ∀ {s}, Square (switches n) s → ∃ i, First s i := fun hs => by
    obtain ⟨i,a,b,c⟩ := (ring_square h).1 hs
    exact ⟨i,a,b,c⟩
  constructor
  · intro s hs
    obtain ⟨i,f⟩ := first hs
    exact turn_around h f
  · intro s t p q j hs ht ne sl ps qs pt qt
    obtain ⟨i,fs⟩ := first hs
    obtain ⟨k,ft⟩ := first ht
    obtain ⟨a,ea,a1,a2⟩ := slide_free sl ps qs
    obtain ⟨b,eb,b1,b2⟩ := slide_free sl pt qt
    have one := sl.one
    have ab : a = b := by omega
    have e : s j = t j := by rw [ea, eb, ab]
    have par := slide_parity sl pt qt
    have bar : ∀ {x : Nat} {i : Fin n}, next i ≠ i → ∀ {p q : Fin n → Nat}, Slide j p q →
        (Slide (if x % 2 = 0 then i else next i) p q ↔ (x % 2 = 0 ∧ j = i) ∨ (x % 2 = 1 ∧ j = next i)) := by
      intro x i _ p q sl
      constructor
      · intro g
        have g := slide_bar sl g
        by_cases c : x % 2 = 0
        · rw [if_pos c] at g; exact .inl ⟨c,g⟩
        · rw [if_neg c] at g; exact .inr ⟨by omega,g⟩
      · rintro (⟨c,rfl⟩ | ⟨c,rfl⟩)
        · rw [if_pos c]; exact sl
        · rw [if_neg (by omega)]; exact sl
    have ni : next i ≠ i := next_ne (by omega) i
    have nk : next k ≠ k := next_ne (by omega) k
    rw [turn_iff h fs ps qs, turn_iff h ft qt pt, bar ni sl, bar nk sl.back]
    have off : ∀ {s t : Cell (Fin n)} {i k : Fin n}, First s i → First t k → j = i → j = next k →
        ∀ l, l ≠ j → (s l).End ∨ (t l).End := by
      intro s t i k fs ft e1 e2 l nl
      by_cases c : l = next i
      · refine .inr (ft.rest l (fun e => ?_) (e2 ▸ nl))
        exact not_both (by omega) (e1.symm.trans e2) (e.symm.trans c)
      · exact .inl (fs.rest l (e1 ▸ nl) c)
    rcases fs.free ⟨a,ea⟩ with e1 | e1 <;> rcases ft.free ⟨b,eb⟩ with e2 | e2
    · have ik : i = k := e1.symm.trans e2
      subst ik
      have o := ups_other fs ft ps pt ne e (.inl ⟨e1,rfl⟩)
      have no : j ≠ next i := fun e => ni (e.symm.trans e1)
      constructor
      · rintro (⟨c,_⟩ | ⟨_,c⟩)
        · exact .inl ⟨by omega,e1⟩
        · exact absurd c no
      · rintro (⟨c,_⟩ | ⟨_,c⟩)
        · exact .inl ⟨by omega,e1⟩
        · exact absurd c no
    · have o := ups_same fs.has ft.has ps pt e (off fs ft e1 e2)
      have no : j ≠ next i := fun e => ni (e.symm.trans e1)
      have no' : j ≠ k := fun e => nk (e2.symm.trans e)
      constructor
      · rintro (⟨c,_⟩ | ⟨_,c⟩)
        · exact .inr ⟨by omega,e2⟩
        · exact absurd c no
      · rintro (⟨_,c⟩ | ⟨c,_⟩)
        · exact absurd c no'
        · exact .inl ⟨by omega,e1⟩
    · have o := ups_same fs.has ft.has ps pt e fun l nl => (off ft fs e2 e1 l nl).symm
      have no : j ≠ i := fun e => ni (e1.symm.trans e)
      have no' : j ≠ next k := fun e => nk (e.symm.trans e2)
      constructor
      · rintro (⟨_,c⟩ | ⟨c,_⟩)
        · exact absurd c no
        · exact .inl ⟨by omega,e2⟩
      · rintro (⟨c,_⟩ | ⟨_,c⟩)
        · exact .inr ⟨by omega,e1⟩
        · exact absurd c no'
    · have ik : i = k := next_inj (e1.symm.trans e2)
      subst ik
      have o := ups_other fs ft ps pt ne e (.inr ⟨e1,rfl⟩)
      have no : j ≠ i := fun e => ni (e1.symm.trans e)
      constructor
      · rintro (⟨_,c⟩ | ⟨c,_⟩)
        · exact absurd c no
        · exact .inr ⟨by omega,e1⟩
      · rintro (⟨_,c⟩ | ⟨c,_⟩)
        · exact absurd c no
        · exact .inr ⟨by omega,e1⟩

/-! ## The ring is a closed surface -/

/-- In a ring of at least four bars no legal cell has more than two free bars. -/
theorem ring_flat (h : 4 ≤ n) {c : Cell (Fin n)} {d : Nat} (l : LegalCell (switches n) c)
    (k : Dim c d) : d ≤ 2 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨i,j,m,a,b,e,fi,fj,fm⟩ := dim_more k (by omega)
  have inn : ∀ x, (c x).Free → (c x).Inner := fun x ⟨y,hy⟩ => by rw [hy]; trivial
  have l := (halfway_cell.1 l).2
  exact no_triangle h (l i j a (inn i fi) (inn j fj)) (l i m b (inn i fi) (inn m fm))
    (l j m e (inn j fj) (inn m fm))

/-- **A ring of `n ≥ 4` switches is a closed surface.** Its legal poses form a closed, connected
and oriented surface made of unit squares. -/
theorem ring_surface (h : 4 ≤ n) : ClosedSurface (switches n) where
  some := ⟨fun _ => 0,halfway_legal.2 ⟨fun _ => Nat.zero_le 2,fun _ _ _ a => nomatch a⟩⟩
  joined _ _ := halfway_connected (Ring n)
  flat _ _ := ring_flat h
  two_sides e he := by
    obtain ⟨p,hp⟩ := corner_some e
    exact cycle_sides (ring_around h (he.1 p hp)) he hp
  around _ := ring_around h
  oriented := ⟨turn,ring_orientation h⟩

/-- **Poses, edges, squares and genus of the ring.** -/
theorem ring_numbers (h : 4 ≤ n) : ∃ V E F : Nat,
    Count (switches n).Legal V ∧ Count (Edge (switches n)) E ∧ Count (Square (switches n)) F ∧
    V = 2^(n-2)*(4+3*n) ∧ E = n*2^(n+1) ∧ F = n*2^n ∧
    (V:Int) - E + F = 2^(n-2) * (4 - n) ∧
    (V:Int) - E + F = 2 - 2 * (1 + (n-4) * 2^(n-3)) := by
  obtain ⟨a,b,c⟩ := ring_counts h
  exact ⟨_,_,_,a,b,c,rfl,rfl,rfl,ring_euler h a b c⟩

end

/-! ## The test for plays -/

section
variable {I : Type} {L : I → I → Prop} {u v w w' x y : List I}

/-- One move of the player on a list of flips. Neighboring flips of two joined bars are exchanged,
or two equal flips in a row are cancelled. -/
inductive Move (L : I → I → Prop) : List I → List I → Prop where
  | exchange (u v : List I) {a b : I} : L a b → Move L (u ++ a :: b :: v) (u ++ b :: a :: v)
  | cancel (u v : List I) (a : I) : Move L (u ++ a :: a :: v) (u ++ v)

/-- Some moves in a row lead from the first list to the second. Nothing is ever put in. -/
inductive Shrinks (L : I → I → Prop) : List I → List I → Prop where
  | stop (w) : Shrinks L w w
  | move {w x y} : Move L w x → Shrinks L x y → Shrinks L w y

/-- Some moves in a row, each forwards or backwards. So equal flips may also be put in. -/
inductive Same (L : I → I → Prop) : List I → List I → Prop where
  | stop (w) : Same L w w
  | move {w x y} : Move L w x → Same L x y → Same L w y
  | back {w x y} : Move L x w → Same L x y → Same L w y

theorem Shrinks.join (a : Shrinks L w x) (b : Shrinks L x y) : Shrinks L w y := by
  induction a with
  | stop => exact b
  | move m _ ih => exact .move m (ih b)

theorem Shrinks.same (a : Shrinks L w x) : Same L w x := by
  induction a with
  | stop => exact .stop _
  | move m _ ih => exact .move m ih

/-- The bars `a` and `b` take turns. After all other flips are forgotten, `a b a b` is left. -/
def TakeTurns [DecidableEq I] (w : List I) (a b : I) : Prop :=
  w.filter (fun c => c = a ∨ c = b) = [a,b,a,b]

/-- Every bar that is flipped in `w` is flipped exactly twice. -/
def EachTwice [DecidableEq I] (w : List I) : Prop := ∀ a, a ∈ w → w.count a = 2

/-! ### Taking turns is never undone -/

variable [DecidableEq I]

/-- A marker on the line of whole numbers. Bar `a` reflects it at 0, bar `b` reflects it at 1/2,
and all other bars leave it alone. -/
def mirror (a b : I) (c : I) (z : Int) : Int := if c = a then -z else if c = b then 1 - z else z

/-- The marker after a list of flips, which acts from the right end. -/
def marker (a b : I) (w : List I) (z : Int) : Int := w.foldr (mirror a b) z

theorem marker_append (a b : I) (u v : List I) (z : Int) :
    marker a b (u ++ v) z = marker a b u (marker a b v z) := List.foldr_append _ _ _ _

theorem mirror_twice (a b c : I) (z : Int) : mirror a b c (mirror a b c z) = z := by
  unfold mirror
  by_cases h : c = a
  · simp only [if_pos h]; omega
  · by_cases g : c = b
    · simp only [if_neg h, if_pos g]; omega
    · simp only [if_neg h, if_neg g]

theorem mirror_swap {a b c d : I} (sym : ∀ i j, L i j → L j i) (no : ¬ L a b) (h : L c d) (z : Int) :
    mirror a b c (mirror a b d z) = mirror a b d (mirror a b c z) := by
  by_cases e : c = d
  · rw [e]
  · unfold mirror
    by_cases c1 : c = a <;> by_cases c2 : c = b <;> by_cases d1 : d = a <;> by_cases d2 : d = b <;>
      simp only [c1, c2, d1, d2, if_true, if_false] <;>
      first
        | rfl
        | exact absurd (c1.trans d1.symm) e
        | exact absurd (c2.trans d2.symm) e
        | (subst c1; subst d2; exact absurd h no)
        | (subst c2; subst d1; exact absurd (sym _ _ h) no)

/-- Every move keeps the marker, if `a` and `b` are not joined. -/
theorem marker_move {a b : I} (sym : ∀ i j, L i j → L j i) (no : ¬ L a b) (m : Move L w x)
    (z : Int) : marker a b w z = marker a b x z := by
  cases m with
  | exchange u v h =>
    rw [marker_append, marker_append]
    exact congrArg (marker a b u) (mirror_swap sym no h _)
  | cancel u v c =>
    rw [marker_append, marker_append]
    exact congrArg (marker a b u) (mirror_twice a b c _)

theorem marker_same {a b : I} (sym : ∀ i j, L i j → L j i) (no : ¬ L a b) (m : Same L w x)
    (z : Int) : marker a b w z = marker a b x z := by
  induction m with
  | stop => rfl
  | move m _ ih => exact (marker_move sym no m z).trans ih
  | back m _ ih => exact (marker_move sym no m z).symm.trans ih

theorem marker_forget (a b : I) (z : Int) : ∀ w : List I,
    marker a b (w.filter fun c => c = a ∨ c = b) z = marker a b w z
  | [] => rfl
  | c :: w => by
    have ih := marker_forget a b z w
    by_cases h : c = a ∨ c = b
    · rw [List.filter_cons_of_pos (by simpa using h)]
      exact congrArg (mirror a b c) ih
    · rw [List.filter_cons_of_neg (by simpa using h), ih]
      show _ = mirror a b c (marker a b w z)
      unfold mirror
      rw [if_neg fun e => h (.inl e), if_neg fun e => h (.inr e)]

/-- **Two bars that are not joined and take turns.** Such a play can never be emptied, not even if
equal flips may be put in. The bars may be flipped any number of times in all. -/
theorem turns_never {a b : I} (sym : ∀ i j, L i j → L j i) (ne : a ≠ b) (no : ¬ L a b)
    (t : TakeTurns w a b) : ¬ Same L w [] := by
  intro s
  have h := marker_same sym no s 0
  rw [← marker_forget, t] at h
  have h : mirror a b a (mirror a b b (mirror a b a (mirror a b b 0))) = 0 := h
  unfold mirror at h
  simp only [if_true, if_neg (Ne.symm ne)] at h
  exact absurd h (by decide)

/-! ### Otherwise the play can be emptied -/

/-- The first flip that repeats an earlier one. -/
theorem first_repeat : ∀ (r l : List I), l.Nodup → ¬ (l ++ r).Nodup →
    ∃ u x m v, l ++ r = u ++ x :: (m ++ x :: v) ∧ (u ++ x :: m).Nodup
  | [], l, h, no => absurd (by rwa [List.append_nil]) no
  | y :: r, l, h, no => by
    by_cases k : y ∈ l
    · obtain ⟨u,m,e⟩ := List.append_of_mem k
      subst e
      exact ⟨u,y,m,r,by simp,h⟩
    · have h' : (l ++ [y]).Nodup := by
        refine List.pairwise_append.2 ⟨h,List.pairwise_singleton _ _,?_⟩
        intro a ha b hb e
        rw [List.mem_singleton] at hb
        subst hb; subst e; exact k ha
      have := first_repeat r (l ++ [y]) h' (by rwa [List.append_assoc])
      rwa [List.append_assoc] at this

omit [DecidableEq I] in
/-- A flip moves through a list of bars that are joined to it. -/
theorem slide_through {x : I} (v : List I) : ∀ (m u : List I), (∀ b, b ∈ m → L x b) →
    Shrinks L (u ++ x :: (m ++ v)) (u ++ (m ++ x :: v))
  | [], _, _ => .stop _
  | b :: m, u, h => by
    refine .move (.exchange u (m ++ v) (h b (List.mem_cons_self _ _))) ?_
    have := slide_through v m (u ++ [b]) fun c hc => h c (List.mem_cons_of_mem _ hc)
    simpa using this

theorem not_mem_count {a : I} {l : List I} (h : l.Nodup) : l.count a ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b l ih =>
    have h := List.pairwise_cons.1 h
    by_cases e : b = a
    · subst e
      have : l.count b = 0 := List.count_eq_zero_of_not_mem fun k => h.1 b k rfl
      rw [List.count_cons_self]; omega
    · rw [List.count_cons_of_ne (Ne.symm e)]; exact ih h.2

omit [DecidableEq I] in
theorem filter_none {P : I → Bool} {l : List I} (h : ∀ a, a ∈ l → P a = false) : l.filter P = [] :=
  List.filter_eq_nil.2 fun a ha => by rw [h a ha]; decide

/-- The flips of two bars, when they are known to occur in a list as often as in `k`. -/
theorem filter_single {x b : I} : ∀ {l : List I}, x ∉ l → l.count b = 1 →
    l.filter (fun c => c = x ∨ c = b) = [b]
  | [], _, h => by simp at h
  | c :: l, hx, h => by
    have cx : c ≠ x := fun e => hx (e ▸ List.mem_cons_self _ _)
    have lx : x ∉ l := fun e => hx (List.mem_cons_of_mem _ e)
    by_cases e : c = b
    · subst e
      rw [List.count_cons_self] at h
      rw [List.filter_cons_of_pos (by simp)]
      congr 1
      apply filter_none
      intro a ha
      have : a ≠ x := fun e => lx (e ▸ ha)
      have : a ≠ c := fun e => by
        have := List.count_pos_iff_mem.2 (e ▸ ha : c ∈ l); omega
      simp [*]
    · rw [List.count_cons_of_ne (Ne.symm e)] at h
      rw [List.filter_cons_of_neg (by simp [cx, e])]
      exact filter_single lx h

theorem empties : ∀ (k : Nat) (w : List I), w.length ≤ k → EachTwice w →
    (∀ a b, a ≠ b → ¬ L a b → ¬ TakeTurns w a b) → Shrinks L w []
  | _, [], _, _, _ => .stop _
  | 0, _ :: _, h, _, _ => by simp at h
  | k+1, c :: w, le, two, free => by
    have rep : ¬ (c :: w).Nodup := fun h => by
      have := not_mem_count (a := c) h; have := two c (List.mem_cons_self _ _); omega
    obtain ⟨u,x,m,v,e,nd⟩ := first_repeat (c :: w) [] .nil rep
    have e : c :: w = u ++ x :: (m ++ x :: v) := e
    rw [e] at le two free ⊢
    have nd' := List.pairwise_append.1 nd
    have xm := List.pairwise_cons.1 nd'.2.1
    have xu : x ∉ u := fun h => nd'.2.2 x h x (List.mem_cons_self _ _) rfl
    have xm' : x ∉ m := fun h => xm.1 x h rfl
    have cx := two x (by simp)
    have xv : x ∉ v := fun h => by
      have := List.count_pos_iff_mem.2 h
      simp only [List.count_append, List.count_cons_self] at cx
      omega
    have joined : ∀ b, b ∈ m → L x b := by
      intro b hb
      apply Classical.byContradiction
      intro no
      have ne : x ≠ b := xm.1 b hb
      apply free x b ne no
      have bu : b ∉ u := fun h => nd'.2.2 b h b (List.mem_cons_of_mem _ hb) rfl
      have cm : m.count b = 1 := by
        have := not_mem_count (a := b) xm.2; have := List.count_pos_iff_mem.2 hb; omega
      have cv : v.count b = 1 := by
        have cb := two b (by simp [hb])
        rw [List.count_append, List.count_cons_of_ne (Ne.symm ne), List.count_append,
          List.count_cons_of_ne (Ne.symm ne), List.count_eq_zero_of_not_mem bu, cm] at cb
        omega
      have fu : u.filter (fun c => c = x ∨ c = b) = [] := filter_none fun a ha => by
        have : a ≠ x := fun e => xu (e ▸ ha)
        have : a ≠ b := fun e => bu (e ▸ ha)
        simp [*]
      unfold TakeTurns
      rw [List.filter_append, fu, List.filter_cons_of_pos (by simp), List.filter_append,
        filter_single xm' cm, List.filter_cons_of_pos (by simp), filter_single xv cv]
      rfl
    have go : Shrinks L (u ++ x :: (m ++ x :: v)) (u ++ (m ++ v)) := by
      refine (slide_through (x :: v) m u joined).join ?_
      have := Move.cancel (L := L) (u ++ m) v x
      rw [List.append_assoc, List.append_assoc] at this
      exact .move this (.stop _)
    have counts : ∀ a, a ≠ x → (u ++ (m ++ v)).count a = (u ++ x :: (m ++ x :: v)).count a := by
      intro a ne
      simp only [List.count_append, List.count_cons_of_ne ne]
    have gone : x ∉ u ++ (m ++ v) := by simp [xu, xm', xv]
    refine go.join (empties k _ ?_ ?_ ?_)
    · simp only [List.length_append, List.length_cons] at le ⊢; omega
    · intro a ha
      have ne : a ≠ x := fun e => gone (e ▸ ha)
      rw [counts a ne]
      apply two
      simp only [List.mem_append, List.mem_cons] at ha ⊢
      rcases ha with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))
    · intro a b ne no t
      have mem : ∀ z, z ∈ [a,b,a,b] → z ∈ u ++ (m ++ v) := by
        intro z hz
        rw [← (t : List.filter _ _ = _)] at hz
        exact (List.mem_filter.1 hz).1
      have ax : a ≠ x := fun e => gone (e ▸ mem a (by simp))
      have bx : b ≠ x := fun e => gone (e ▸ mem b (by simp))
      apply free a b ne no
      unfold TakeTurns at t ⊢
      rw [← t]
      have px : ∀ r : List I, (x :: r).filter (fun c => c = a ∨ c = b) =
          r.filter fun c => c = a ∨ c = b := fun r =>
        List.filter_cons_of_neg (by simp [Ne.symm ax, Ne.symm bx])
      rw [List.filter_append, px, List.filter_append, px, List.filter_append, List.filter_append]

/-- **The player's test.** Let every bar be flipped exactly twice. Then exchanges of neighboring
flips of joined bars and cancellations of two equal flips in a row empty the play exactly when no
two bars that are not joined take turns. -/
theorem each_twice (sym : ∀ a b, L a b → L b a) (two : EachTwice w) :
    Shrinks L w [] ↔ ∀ a b, a ≠ b → ¬ L a b → ¬ TakeTurns w a b :=
  ⟨fun s _ _ ne no t => turns_never sym ne no t s.same,empties _ w (Nat.le_refl _) two⟩

/-- **Putting flips in never helps** such a play. -/
theorem each_twice_same (sym : ∀ a b, L a b → L b a) (two : EachTwice w) :
    Same L w [] ↔ Shrinks L w [] :=
  ⟨fun s => empties _ w (Nat.le_refl _) two fun _ _ ne no t => turns_never sym ne no t s,
    Shrinks.same⟩

end

/-! ## What the test says about the machine -/

section
variable {I : Type} {L : I → I → Prop} {p q r : I → Nat} {w x : List I} {i j : I}
  {α β : List (I → Nat)}

/-- One step of the player. One bar moves by one place. -/
def Step (p q : I → Nat) : Prop := ∃ i, Slide i p q

/-- **Deforming a play.** `α` and `β` list the poses after `p` of two plays. They are deformed
into each other through legal poses by two changes: put in or take out a step that is undone at
once, and go around a legal square the other way. -/
def Deforms (M : Machine I) : (I → Nat) → List (I → Nat) → List (I → Nat) → Prop :=
  StepGraphs.Homotopic Step M.Legal

/-- No bar is halfway, every bar stands at 0 or at 2. -/
def AtEnds (p : I → Nat) : Prop := ∀ i, p i = 0 ∨ p i = 2

theorem Same.join {y : List I} (a : Same L w x) (b : Same L x y) : Same L w y := by
  induction a with
  | stop => exact b
  | move m _ ih => exact .move m (ih b)
  | back m _ ih => exact .back m (ih b)

theorem Same.flip (a : Same L w x) : Same L x w := by
  induction a with
  | stop => exact .stop _
  | move m _ ih => exact ih.join (.back m (.stop _))
  | back m _ ih => exact ih.join (.move m (.stop _))

theorem Move.ahead (u : List I) (m : Move L w x) : Move L (u ++ w) (u ++ x) := by
  cases m with
  | exchange v z h =>
    rw [← List.append_assoc, ← List.append_assoc]; exact .exchange _ _ h
  | cancel v z a =>
    rw [← List.append_assoc, ← List.append_assoc]; exact .cancel _ _ a

theorem Same.ahead (u : List I) (a : Same L w x) : Same L (u ++ w) (u ++ x) := by
  induction a with
  | stop => exact .stop _
  | move m _ ih => exact .move (m.ahead u) ih
  | back m _ ih => exact .back (m.ahead u) ih

/-! ### From plays to lists of flips -/

open Classical in
/-- A step between halfway and 2 is written down as a flip of its bar. A step between 0 and
halfway is not written down. -/
noncomputable def letter (p q : I → Nat) : List I :=
  if h : ∃ i, Slide i p q ∧ 1 ≤ p i ∧ 1 ≤ q i then [Classical.choose h] else []

theorem letter_high (s : Slide i p q) (a : 1 ≤ p i) (b : 1 ≤ q i) : letter p q = [i] := by
  have h : ∃ i, Slide i p q ∧ 1 ≤ p i ∧ 1 ≤ q i := ⟨i,s,a,b⟩
  unfold letter
  rw [dif_pos h, slide_bar (Classical.choose_spec h).1 s]

theorem letter_low (s : Slide i p q) (a : p i = 0 ∨ q i = 0) : letter p q = [] := by
  unfold letter
  refine dif_neg ?_
  rintro ⟨j,t,u,v⟩
  rw [slide_bar t s] at u v
  omega

/-- The flips written down during a play. -/
noncomputable def record : (I → Nat) → List (I → Nat) → List I
  | _, [] => []
  | p, q :: α => letter p q ++ record q α

theorem letter_cases (s : Slide i p q) :
    (letter p q = [i] ∧ 1 ≤ p i ∧ 1 ≤ q i) ∨ (letter p q = [] ∧ (p i = 0 ∨ q i = 0)) := by
  by_cases h : p i = 0 ∨ q i = 0
  · exact .inr ⟨letter_low s h,h⟩
  · exact .inl ⟨letter_high s (by omega) (by omega),by omega,by omega⟩

/-- A step and its undo are written down as nothing or as two equal flips. -/
theorem letter_back (s : Slide i p q) (α : List (I → Nat)) :
    Same L (record p (q :: p :: α)) (record p α) := by
  show Same L (letter p q ++ (letter q p ++ record p α)) (record p α)
  rcases letter_cases s with ⟨e,a,b⟩ | ⟨e,a⟩
  · rw [e, letter_high s.back b a]
    exact .move (.cancel [] _ i) (.stop _)
  · rw [e, letter_low s.back a.symm]
    exact .stop _

/-- The two ways around a legal square are written down as the same list, up to an exchange of
joined bars. -/
theorem letter_square {c d e f : I → Nat} (pc : (halfway L).Legal c) (pd : (halfway L).Legal d)
    (pe : (halfway L).Legal e) (pf : (halfway L).Legal f) (cd : Step c d) (de : Step d e)
    (cf : Step c f) (fe : Step f e) (α : List (I → Nat)) :
    Same L (record c (d :: e :: α)) (record c (f :: e :: α)) := by
  by_cases ec : e = c
  · subst ec
    obtain ⟨i,s⟩ := cd
    obtain ⟨j,t⟩ := cf
    exact (letter_back s α).join (letter_back t α).flip
  by_cases df : d = f
  · subst df; exact .stop _
  obtain ⟨i,ci⟩ := cd
  obtain ⟨j,dj⟩ := de
  obtain ⟨k,ck⟩ := cf
  obtain ⟨l,fl⟩ := fe
  have differ : i ≠ k := by
    rintro rfl
    -- both ways start with the same bar in different directions, so they end differently
    have a := ci.one
    have b := ck.one
    have ne : d i ≠ f i := fun h => df (funext fun m => by
      by_cases g : m = i
      · rw [g]; exact h
      · rw [ci.rest m g, ck.rest m g])
    have key : j = i ∧ l = i := by
      have u := dj.one; have v := fl.one
      by_cases x : j = i
      · by_cases y : l = i
        · exact ⟨x,y⟩
        · subst x
          have a2 := dj.rest l y
          have a3 := ci.rest l y
          have a4 := ck.rest l y
          omega
      · by_cases y : l = i
        · subst y
          have a1 := dj.rest l (Ne.symm x)
          omega
        · have a1 := dj.rest i (Ne.symm x)
          have a2 := fl.rest i (Ne.symm y)
          omega
    rw [key.1] at dj
    rw [key.2] at fl
    have u := dj.one; have v := fl.one
    apply ec
    funext m
    by_cases g : m = i
    · rw [g]; omega
    · rw [dj.rest m g, ci.rest m g]
  have jk : j = k := Classical.byContradiction fun ne => by
    have a1 := dj.rest k (Ne.symm ne)
    have a2 := ci.rest k (Ne.symm differ)
    have a3 := ck.one
    by_cases y : l = k
    · -- then bar `i` moves only on the first way
      subst y
      have b1 := fl.rest i differ
      have b2 := ck.rest i differ
      have b3 := ci.one
      by_cases z : j = i
      · subst z
        exact ec (funext fun m => by
          by_cases g : m = j
          · rw [g, b1, b2]
          · rw [dj.rest m g, ci.rest m g])
      · have b4 := dj.rest i (Ne.symm z)
        omega
    · have := fl.rest k (Ne.symm y)
      omega
  have li : l = i := Classical.byContradiction fun ne => by
    have a1 := fl.rest i (Ne.symm ne)
    have a2 := ck.rest i differ
    have a3 := ci.one
    have a4 := dj.rest i (by rw [jk]; exact differ)
    omega
  subst jk
  subst li
  have f1 : f l = c l := ck.rest l differ
  have f2 : e l = d l := dj.rest l differ
  have f3 : d j = c j := ci.rest j (Ne.symm differ)
  have f4 : e j = f j := fl.rest j (Ne.symm differ)
  show Same L (letter c d ++ (letter d e ++ record e α)) (letter c f ++ (letter f e ++ record e α))
  rcases letter_cases ci with ⟨e1,a1,a2⟩ | ⟨e1,a⟩
  · rw [e1, letter_high fl (by omega) (by omega)]
    rcases letter_cases dj with ⟨e2,b1,b2⟩ | ⟨e2,b⟩
    · rw [e2, letter_high ck (by omega) (by omega)]
      have joined : L l j := by
        have c1 := ci.one
        have c2 := dj.one
        have t1 := pc.low l; have t2 := pd.low l; have t3 := pc.low j; have t4 := pe.low j
        have t1 : c l ≤ 2 := t1
        have t2 : d l ≤ 2 := t2
        have t3 : c j ≤ 2 := t3
        have t4 : e j ≤ 2 := t4
        by_cases u : c l = 1 <;> by_cases v : c j = 1
        · exact pc.fit l j differ u v
        · exact pf.fit l j differ (by omega) (by omega)
        · exact pd.fit l j differ (by omega) (by omega)
        · exact pe.fit l j differ (by omega) (by omega)
      exact .move (.exchange [] _ joined) (.stop _)
    · rw [e2, letter_low ck (by omega)]
      exact .stop _
  · rw [e1, letter_low fl (by omega)]
    rcases letter_cases dj with ⟨e2,b1,b2⟩ | ⟨e2,b⟩
    · rw [e2, letter_high ck (by omega) (by omega)]; exact .stop _
    · rw [e2, letter_low ck (by omega)]; exact .stop _

/-- Deforming a play changes its record only by moves and their inverses. -/
theorem deforms_record (h : Deforms (halfway L) p α β) :
    (halfway L).Legal p → Same L (record p α) (record p β) := by
  unfold Deforms at h
  induction h with
  | refl => exact fun _ => .stop _
  | symm _ ih => exact fun l => (ih l).flip
  | trans _ _ ih1 ih2 => exact fun l => (ih1 l).join (ih2 l)
  | cons pd _ _ ih => exact fun _ => (ih pd).ahead _
  | back α _ s => exact fun _ => s.elim fun _ s => letter_back s α
  | square α pd pe pf a b c d => exact fun l => letter_square l pd pe pf a b c d α

/-! ### From lists of flips to plays -/

variable [DecidableEq I]

/-- The pose after bar `i` has been flipped. -/
def flipped (p : I → Nat) (i : I) : I → Nat := put p i (2 - p i)

/-- **A list of flips as a play.** A flip takes a bar from one end through halfway to the other
end. The result lists the poses after `p`. -/
def flips : (I → Nat) → List I → List (I → Nat)
  | _, [] => []
  | p, i :: w => put p i 1 :: flipped p i :: flips (flipped p i) w

/-- The pose after all flips of a list. -/
def after : (I → Nat) → List I → (I → Nat)
  | p, [] => p
  | p, i :: w => after (flipped p i) w

theorem put_same (f : I → Nat) (i : I) (a b : Nat) : put (put f i a) i b = put f i b := by
  funext j
  by_cases e : j = i
  · rw [e, put_at, put_at]
  · rw [put_off e, put_off e, put_off e]

theorem put_comm (f : I → Nat) {i j : I} (ne : i ≠ j) (a b : Nat) :
    put (put f i a) j b = put (put f j b) i a := by
  funext k
  by_cases e : k = i
  · subst e; rw [put_off ne, put_at, put_at]
  · by_cases e' : k = j
    · subst e'; rw [put_at, put_off e, put_at]
    · rw [put_off e', put_off e, put_off e, put_off e']

theorem put_id (f : I → Nat) (i : I) : put f i (f i) = f := by
  funext j
  by_cases e : j = i
  · rw [e, put_at]
  · rw [put_off e]

theorem put_slide (f : I → Nat) (i : I) {a b : Nat} (h : b = a+1 ∨ a = b+1) :
    Step (put f i a) (put f i b) :=
  ⟨i,by rw [put_at, put_at]; exact h,fun j ne => by rw [put_off ne, put_off ne]⟩

omit [DecidableEq I] in
theorem AtEnds.legal (h : AtEnds p) : (halfway L).Legal p :=
  halfway_legal.2 ⟨fun i => by have := h i; omega,fun i _ _ a => by have := h i; omega⟩

theorem AtEnds.flip (h : AtEnds p) (i : I) : AtEnds (flipped p i) := by
  intro j
  by_cases e : j = i
  · subst e; unfold flipped; rw [put_at]; have := h j; omega
  · unfold flipped; rw [put_off e]; exact h j

/-- With two bars moved from a pose without halfway bars the pose stays legal, if the two bars are
joined or only one of them is halfway. -/
theorem two_legal (h : AtEnds p) (sym : ∀ a b, L a b → L b a) {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2)
    (ok : a = 1 → b = 1 → L i j) : (halfway L).Legal (put (put p i a) j b) := by
  refine halfway_legal.2 ⟨?_,?_⟩
  · intro k
    by_cases e : k = j
    · subst e; rw [put_at]; exact hb
    · rw [put_off e]
      by_cases e : k = i
      · subst e; rw [put_at]; exact ha
      · rw [put_off e]; have := h k; omega
  · have who : ∀ k, put (put p i a) j b k = 1 → (k = j ∧ b = 1) ∨ (k = i ∧ k ≠ j ∧ a = 1) := by
      intro k hk
      by_cases e : k = j
      · subst e; rw [put_at] at hk; exact .inl ⟨rfl,hk⟩
      · rw [put_off e] at hk
        by_cases e' : k = i
        · subst e'; rw [put_at] at hk; exact .inr ⟨rfl,e,hk⟩
        · rw [put_off e'] at hk; have := h k; omega
    intro k l ne hk hl
    rcases who k hk with ⟨e1,a1⟩ | ⟨e1,_,a1⟩ <;> rcases who l hl with ⟨e2,a2⟩ | ⟨e2,_,a2⟩
    · exact absurd (e1.trans e2.symm) ne
    · rw [e1, e2]; exact sym _ _ (ok a2 a1)
    · rw [e1, e2]; exact ok a1 a2
    · exact absurd (e1.trans e2.symm) ne

theorem one_legal (h : AtEnds p) (i : I) : (halfway L).Legal (put p i 1) := by
  refine halfway_legal.2 ⟨fun k => ?_,fun k l ne hk hl => ?_⟩
  · by_cases e : k = i
    · subst e; rw [put_at]; decide
    · rw [put_off e]; have := h k; omega
  · have who : ∀ k, put p i 1 k = 1 → k = i := fun k hk => Classical.byContradiction fun e => by
      rw [put_off e] at hk; have := h k; omega
    exact absurd ((who k hk).trans (who l hl).symm) ne

theorem first_half (h : AtEnds p) (i : I) : Step p (put p i 1) := by
  have := put_slide p i (a := p i) (b := 1) (by have := h i; omega)
  rwa [put_id] at this

theorem second_half (h : AtEnds p) (i : I) : Step (put p i 1) (flipped p i) :=
  put_slide p i (by have := h i; omega)

/-- A list of flips is a play through legal poses. -/
theorem flips_play (L : I → I → Prop) : ∀ (w : List I) {p : I → Nat}, AtEnds p →
    StepGraphs.Play Step (halfway L).Legal p (flips p w) (after p w)
  | [], _, h => .stop h.legal
  | i :: w, _, h => .move h.legal (first_half h i)
      (.move (one_legal h i) (second_half h i) (flips_play L w (h.flip i)))

theorem after_ends : ∀ (w : List I) {p : I → Nat}, AtEnds p → AtEnds (after p w)
  | [], _, h => h
  | i :: w, _, h => after_ends w (h.flip i)

/-- Flips put back every bar that is flipped an even number of times. -/
theorem after_at : ∀ (w : List I) {p : I → Nat}, AtEnds p → ∀ i,
    after p w i = if w.count i % 2 = 0 then p i else 2 - p i
  | [], _, _, _ => rfl
  | j :: w, p, h, i => by
    have ih := after_at w (h.flip j) i
    show after (flipped p j) w i = _
    rw [ih]
    by_cases e : i = j
    · subst e
      have v : flipped p i i = 2 - p i := put_at _ _ _
      rw [v, List.count_cons_self]
      have := h i
      by_cases c : w.count i % 2 = 0
      · rw [if_pos c, if_neg (by omega)]
      · rw [if_neg c, if_pos (by omega)]; omega
    · have v : flipped p j i = p i := put_off e
      rw [v, List.count_cons_of_ne e]

theorem after_twice (h : AtEnds p) (two : EachTwice w) : after p w = p := by
  funext i
  rw [after_at w h i]
  by_cases m : i ∈ w
  · rw [two i m]; rfl
  · rw [List.count_eq_zero_of_not_mem m]; rfl

theorem flips_append : ∀ (u : List I) (p : I → Nat) (v : List I),
    flips p (u ++ v) = flips p u ++ flips (after p u) v
  | [], _, _ => rfl
  | i :: u, p, v => by
    show _ :: _ :: flips _ (u ++ v) = _ :: _ :: (flips _ u ++ _)
    rw [flips_append u]; rfl

theorem flipped_twice (h : AtEnds p) (i : I) : flipped (flipped p i) i = p := by
  unfold flipped
  rw [put_same, put_at]
  have : 2 - (2 - p i) = p i := by have := h i; omega
  rw [this, put_id]

theorem cancel_deforms (h : AtEnds p) (i : I) (v : List I) :
    Deforms (halfway L) p (flips p (i :: i :: v)) (flips p v) := by
  have e1 : put (flipped p i) i 1 = put p i 1 := put_same _ _ _ _
  show StepGraphs.Homotopic _ _ p (put p i 1 :: flipped p i :: put (flipped p i) i 1 ::
    flipped (flipped p i) i :: flips (flipped (flipped p i) i) v) _
  rw [e1, flipped_twice h]
  exact (StepGraphs.Homotopic.cons (one_legal h i) (first_half h i)
    (.back _ (h.flip i).legal (second_half h i))).trans (.back _ (one_legal h i) (first_half h i))

theorem exchange_deforms (sym : ∀ a b, L a b → L b a) (h : AtEnds p) (l : L i j) (v : List I) :
    Deforms (halfway L) p (flips p (i :: j :: v)) (flips p (j :: i :: v)) := by
  by_cases ne : i = j
  · subst ne; exact .refl _ _
  have hi := h i
  have hj := h j
  -- the pose with `i` at `a` and `j` at `b`
  let g : Nat → Nat → I → Nat := fun a b => put (put p i a) j b
  have legal : ∀ {a b}, a ≤ 2 → b ≤ 2 → (halfway L).Legal (g a b) := fun ha hb =>
    two_legal h sym ha hb fun _ _ => l
  have mi : ∀ {a a' b}, (a' = a+1 ∨ a = a'+1) → Step (g a b) (g a' b) := fun {a a' b} k => by
    show Step (put (put p i a) j b) (put (put p i a') j b)
    rw [put_comm p ne, put_comm p ne]; exact put_slide _ i k
  have mj : ∀ {a b b'}, (b' = b+1 ∨ b = b'+1) → Step (g a b) (g a b') := fun k => put_slide _ j k
  have gi : ∀ a, put p i a = g a (p j) := fun a => by
    have := put_id (put p i a) j
    rw [put_off (Ne.symm ne)] at this
    exact this.symm
  have gj : ∀ b, put p j b = g (p i) b := fun b => by
    show _ = put (put p i (p i)) j b
    rw [put_id]
  have start : p = g (p i) (p j) := by rw [← gj, put_id]
  have a1 : flips p (i :: j :: v) = g 1 (p j) :: g (2-p i) (p j) :: g (2-p i) 1 ::
      g (2-p i) (2-p j) :: flips (g (2-p i) (2-p j)) v := by
    have e : flipped (flipped p i) j = g (2-p i) (2-p j) := by
      show put (put p i (2-p i)) j (2 - put p i (2-p i) j) = _
      rw [put_off (Ne.symm ne)]
    show put p i 1 :: put p i (2-p i) :: put (put p i (2-p i)) j 1 :: flipped (flipped p i) j ::
      flips (flipped (flipped p i) j) v = _
    have e2 : put (put p i (2-p i)) j 1 = g (2-p i) 1 := rfl
    rw [e, e2, gi, gi]
  have a2 : flips p (j :: i :: v) = g (p i) 1 :: g (p i) (2-p j) :: g 1 (2-p j) ::
      g (2-p i) (2-p j) :: flips (g (2-p i) (2-p j)) v := by
    have e : flipped (flipped p j) i = g (2-p i) (2-p j) := by
      show put (put p j (2-p j)) i (2 - put p j (2-p j) i) = put (put p i (2-p i)) j (2-p j)
      rw [put_off ne, put_comm p ne]
    have e' : put (put p j (2-p j)) i 1 = g 1 (2-p j) := (put_comm p ne _ _).symm
    show put p j 1 :: put p j (2-p j) :: put (put p j (2-p j)) i 1 :: flipped (flipped p j) i ::
      flips (flipped (flipped p j) i) v = _
    rw [e, e', gj, gj]
  rw [a1, a2]
  have pi1 : 1 = p i + 1 ∨ p i = 1 + 1 := by omega
  have pi2 : 2 - p i = 1 + 1 ∨ 1 = 2 - p i + 1 := by omega
  have pj1 : 1 = p j + 1 ∨ p j = 1 + 1 := by omega
  have pj2 : 2 - p j = 1 + 1 ∨ 1 = 2 - p j + 1 := by omega
  have li : p i ≤ 2 := by omega
  have lj : p j ≤ 2 := by omega
  have ki : 2 - p i ≤ 2 := by omega
  have kj : 2 - p j ≤ 2 := by omega
  have k1 : 1 ≤ 2 := by decide
  generalize flips (g (2-p i) (2-p j)) v = z
  have go : StepGraphs.Homotopic Step (halfway L).Legal (g (p i) (p j))
      (g 1 (p j) :: g (2-p i) (p j) :: g (2-p i) 1 :: g (2-p i) (2-p j) :: z)
      (g (p i) 1 :: g (p i) (2-p j) :: g 1 (2-p j) :: g (2-p i) (2-p j) :: z) := by
    have s1 : StepGraphs.Homotopic Step (halfway L).Legal (g (p i) (p j))
        (g 1 (p j) :: g (2-p i) (p j) :: g (2-p i) 1 :: g (2-p i) (2-p j) :: z)
        (g 1 (p j) :: g 1 1 :: g (2-p i) 1 :: g (2-p i) (2-p j) :: z) :=
      .cons (legal k1 lj) (mi pi1)
        (.square _ (legal ki lj) (legal ki k1) (legal k1 k1) (mi pi2) (mj pj1) (mj pj1) (mi pi2))
    have s2 : StepGraphs.Homotopic Step (halfway L).Legal (g (p i) (p j))
        (g 1 (p j) :: g 1 1 :: g (2-p i) 1 :: g (2-p i) (2-p j) :: z)
        (g (p i) 1 :: g 1 1 :: g (2-p i) 1 :: g (2-p i) (2-p j) :: z) :=
      .square _ (legal k1 lj) (legal k1 k1) (legal li k1) (mi pi1) (mj pj1) (mj pj1) (mi pi1)
    have s3 : StepGraphs.Homotopic Step (halfway L).Legal (g (p i) (p j))
        (g (p i) 1 :: g 1 1 :: g (2-p i) 1 :: g (2-p i) (2-p j) :: z)
        (g (p i) 1 :: g 1 1 :: g 1 (2-p j) :: g (2-p i) (2-p j) :: z) :=
      .cons (legal li k1) (mj pj1) (.cons (legal k1 k1) (mi pi1)
        (.square _ (legal ki k1) (legal ki kj) (legal k1 kj) (mi pi2) (mj pj2) (mj pj2) (mi pi2)))
    have s4 : StepGraphs.Homotopic Step (halfway L).Legal (g (p i) (p j))
        (g (p i) 1 :: g 1 1 :: g 1 (2-p j) :: g (2-p i) (2-p j) :: z)
        (g (p i) 1 :: g (p i) (2-p j) :: g 1 (2-p j) :: g (2-p i) (2-p j) :: z) :=
      .cons (legal li k1) (mj pj1)
        (.square _ (legal k1 k1) (legal k1 kj) (legal li kj) (mi pi1) (mj pj2) (mj pj2) (mi pi1))
    exact s1.trans (s2.trans (s3.trans s4))
  show StepGraphs.Homotopic Step (halfway L).Legal p _ _
  rw [← start] at go
  exact go

theorem move_deforms (sym : ∀ a b, L a b → L b a) (h : AtEnds p) (m : Move L w x) :
    Deforms (halfway L) p (flips p w) (flips p x) := by
  cases m with
  | exchange u v l =>
    rw [flips_append, flips_append]
    exact StepGraphs.Homotopic.left (flips_play L u h) (exchange_deforms sym (after_ends u h) l v)
  | cancel u v a =>
    rw [flips_append, flips_append]
    exact StepGraphs.Homotopic.left (flips_play L u h) (cancel_deforms (after_ends u h) a v)

theorem same_deforms (sym : ∀ a b, L a b → L b a) (h : AtEnds p) (s : Same L w x) :
    Deforms (halfway L) p (flips p w) (flips p x) := by
  induction s with
  | stop => exact .refl _ _
  | move m _ ih => exact (move_deforms sym h m).trans ih
  | back m _ ih => exact (move_deforms sym h m).symm.trans ih

theorem record_flips : ∀ (w : List I) {p : I → Nat}, AtEnds p → record p (flips p w) = w
  | [], _, _ => rfl
  | i :: w, p, h => by
    have ih := record_flips w (h.flip i)
    show letter p (put p i 1) ++ (letter (put p i 1) (flipped p i) ++ record _ (flips _ w)) = _
    rw [ih]
    have at1 : put p i 1 i = 1 := put_at _ _ _
    have at2 : flipped p i i = 2 - p i := put_at _ _ _
    obtain ⟨j,s⟩ := first_half h i
    obtain ⟨k,t⟩ := second_half h i
    have sj : j = i := Classical.byContradiction fun ne => by
      have := s.one; rw [put_off ne] at this; omega
    have tk : k = i := Classical.byContradiction fun ne => by
      have := t.one; unfold flipped at this; rw [put_off ne, put_off ne] at this; omega
    subst sj
    subst tk
    rcases h k with e | e
    · rw [letter_low s (.inl e), letter_high t (by omega) (by omega)]; rfl
    · rw [letter_high s (by omega) (by omega), letter_low t (.inr (by omega))]; rfl

/-- **Plays and lists.** Two lists of flips, played from a pose without halfway bars, deform into
each other through legal poses exactly when exchanges of neighboring flips of joined bars,
cancellations of equal flips in a row and the inverse moves lead from one list to the other. -/
theorem deforms_iff (sym : ∀ a b, L a b → L b a) (h : AtEnds p) :
    Deforms (halfway L) p (flips p w) (flips p x) ↔ Same L w x := by
  constructor
  · intro d
    have := deforms_record d h.legal
    rwa [record_flips w h, record_flips x h] at this
  · exact same_deforms sym h

/-- **The test for plays of the machine.** Start at a pose without halfway bars and flip every bar
of a list exactly twice. This is a play through legal poses that returns to its start. It can be
deformed through legal poses into doing nothing exactly when no two bars that are not joined take
turns. -/
theorem play_test (sym : ∀ a b, L a b → L b a) (h : AtEnds p) (two : EachTwice w) :
    StepGraphs.Play Step (halfway L).Legal p (flips p w) p ∧
    (Deforms (halfway L) p (flips p w) [] ↔ ∀ a b, a ≠ b → ¬ L a b → ¬ TakeTurns w a b) := by
  constructor
  · have := flips_play L w h
    rwa [after_twice h two] at this
  · exact ((deforms_iff (x := []) sym h).trans (each_twice_same sym two)).trans (each_twice sym two)

end

/-! ### The two plays of the note -/

instance (n : Nat) (i j : Fin n) : Decidable (Ring n i j) :=
  inferInstanceAs (Decidable (j = next i ∨ i = next j))

instance {I : Type} [DecidableEq I] (w : List I) (a b : I) : Decidable (TakeTurns w a b) :=
  inferInstanceAs (Decidable (_ = _))

instance {I : Type} [DecidableEq I] (w : List I) : Decidable (EachTwice w) :=
  inferInstanceAs (Decidable (∀ a, a ∈ w → w.count a = 2))

/-- **Two plays on five switches**, which start with all switches at 0. The bars 1 to 5 of the note
are 0 to 4 here. Play A is 1 5 2 1 3 2 4 3 5 4 and can be deformed into doing nothing. Play B is
1 5 2 3 1 2 4 3 5 4 and cannot, because 1 and 3 take turns. -/
theorem five_switches :
    Deforms (switches 5) (fun _ => 0) (flips (fun _ => 0) [0,4,1,0,2,1,3,2,4,3]) [] ∧
    ¬ Deforms (switches 5) (fun _ => 0) (flips (fun _ => 0) [0,4,1,2,0,1,3,2,4,3]) [] := by
  have sym : ∀ a b : Fin 5, Ring 5 a b → Ring 5 b a := fun _ _ => Ring.symm
  constructor
  · exact (play_test sym (fun _ => .inl rfl) (by decide)).2.2 (by decide)
  · intro d
    exact (play_test sym (fun _ => .inl rfl) (by decide)).2.1 d 0 2 (by decide) (by decide)
      (by decide)

end SwitchRing
