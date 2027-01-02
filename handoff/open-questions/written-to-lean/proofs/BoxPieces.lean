-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
/-!
Into how many pieces a box can cut a region of a machine whose bars object only in pairs.

A machine has `n` bars. Bar `i` stands at a place `0, ..., top i`, and a rule for each pair of bars
says which two places may occur together. A region is the set of all legal poses that can be reached
from one pose. A box allows for every bar some set of places. The part of the region in the box
falls into pieces, which are joined by steps that stay inside the box.

* `box_pieces`: with at most `k ≥ 2` places per bar there are at most `(k-1)^n` pieces.
  `apart_bound` says the same for a list of poses that are pairwise not joined inside the box.
* `box_pieces_better`: there are at most `⌈k/2⌉ (k-1)^(n-1)` pieces when `n ≥ 1`.
* `never_reached`: for `k ≥ 4` the number `(k-1)^n` is never reached.
* `one_bar_limited`: if the box limits only one bar there are at most `⌊2k/3⌋ (k-1)^(n-1)` pieces.
* `two_places`: with two places per bar the region stays in one piece.
* `three_places`: the free machine with three places and every bar kept off its middle place falls
  into exactly `2^n` pieces. `free_pieces` is the same for every number of places and the even
  places: exactly `⌈k/2⌉^n` pieces.
* `largest_two`, `largest_three`, `largest_one_bar`, `largest_four_two`: the largest number of pieces
  is 1 for two places, `2^n` for three places, `⌈k/2⌉` for one bar with `k` places, and 5 for two
  bars with four places.
* `reach_mul`: machines side by side multiply their pieces.
* `reach_twelve`, `reach_twenty_eight`, `four_places_many`: with four places per bar some machine has
  12 pieces for three bars, 28 for four bars and `28^a` for `4a` bars, so more than `⌈k/2⌉^n`.
* `four_places_bound`: with four places per bar there are at most `5 * 3^(n-2)` pieces for `n ≥ 2`.

`Machine`, `Legal`, `Slide` and `Steps` are those of PairGates.lean. `InBox B p` says that the pose
`p` lies in the box `B`. `Inside M B p q` is a play from `p` to `q` inside the box. `Cut M B o p`
says that `p` is a legal pose of the region of `o` in the box. `Pieces M B o c` says that there are
exactly `c` pieces, and `pieces_unique` that `c` is determined. `Largest k n c` says that no machine
with `n` bars of at most `k` places gives more than `c` pieces and that some machine and some box
that excludes a place give `c`. `Reach k n c` says that some such machine gives at least `c`. The
upper bounds also hold for a box that excludes nothing.

The proof cuts at a bar that the box limits. Each of its places that is left turns the rules of this
bar into a box for the other bars, and the region of all bars shows the other bars in one region.

Not covered: the largest number of pieces for four or more places and more bars than named above, and
the length of a shortest play inside a piece. See research/bars/long_plays.md.
-/

namespace BoxPieces
open PairGates
universe u v

/-! ## Counting -/

theorem filter_split {α : Type v} (f : α → Bool) (l : List α) :
    l.length = (l.filter f).length + (l.filter (fun a => !f a)).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [List.filter_cons, h] <;> omega

/-- The sum of `w 0`, ..., `w (K-1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | K+1, w => sumTo K w + w K

theorem length_le_sum {α : Type v} (f : α → Nat) (w : Nat → Nat) : ∀ (K : Nat) (l : List α),
    (∀ a, a ∈ l → f a < K) → (∀ v, v < K → (l.filter (fun a => f a == v)).length ≤ w v) →
    l.length ≤ sumTo K w
  | 0, l, low, _ => by
    cases l with
    | nil => exact Nat.le_refl _
    | cons a l => exact absurd (low a (List.mem_cons_self _ _)) (Nat.not_lt_zero _)
  | K+1, l, low, fib => by
    have s := filter_split (fun a => f a == K) l
    have top := fib K (Nat.lt_succ_self K)
    have rest := length_le_sum f w K (l.filter (fun a => !(f a == K)))
      (fun a m => by
        have m := List.mem_filter.1 m
        have lo := low a m.1
        have ne : f a ≠ K := by simpa using m.2
        omega)
      (fun v hv => by
        refine Nat.le_trans ?_ (fib v (by omega))
        have e : (l.filter (fun a => !(f a == K))).filter (fun a => f a == v) =
            l.filter (fun a => f a == v) := by
          rw [List.filter_filter]
          congr 1
          funext a
          by_cases h : f a = v
          · have : f a ≠ K := by omega
            simp [h]; omega
          · simp [h]
        rw [e]; exact Nat.le_refl _)
    show l.length ≤ sumTo K w + w K
    omega

theorem sumTo_const (c : Nat) : ∀ K, sumTo K (fun _ => c) = K * c
  | 0 => (Nat.zero_mul c).symm
  | K+1 => by rw [sumTo,sumTo_const c K,Nat.succ_mul]

theorem sumTo_skip (c x : Nat) : ∀ K, x < K → sumTo K (fun v => if v = x then 0 else c) = (K-1) * c
  | 0, h => absurd h (Nat.not_lt_zero _)
  | K+1, h => by
    by_cases e : K = x
    · subst e
      have : ∀ J, J ≤ K → sumTo J (fun v => if v = K then 0 else c) = J * c := by
        intro J
        induction J with
        | zero => intro _; exact (Nat.zero_mul c).symm
        | succ J ih =>
          intro hJ
          rw [sumTo,ih (by omega),if_neg (by omega),Nat.succ_mul]
      rw [sumTo,this K (Nat.le_refl _),if_pos rfl]; rfl
    · rw [sumTo,sumTo_skip c x K (by omega),if_neg e]
      obtain ⟨J,rfl⟩ : ∃ J, K = J+1 := ⟨K-1,by omega⟩
      show J * c + c = (J+1) * c
      rw [Nat.succ_mul]

theorem filter_none {α : Type v} {f : α → Nat} {l : List α} {v : Nat} (no : ∀ a, a ∈ l → f a ≠ v) :
    (l.filter (fun a => f a == v)).length ≤ 0 := by
  have : l.filter (fun a => f a == v) = [] := by
    apply List.filter_eq_nil.2
    intro a m h
    exact no a m (by simpa using h)
  rw [this]; exact Nat.le_refl _

/-- Elements with pairwise different labels below `N` are at most `N`. -/
theorem labels {α : Type v} (f : α → Nat) (N : Nat) (l : List α) (low : ∀ a, a ∈ l → f a < N)
    (apart : l.Pairwise (fun a b => f a ≠ f b)) : l.length ≤ N := by
  have := length_le_sum f (fun _ => 1) N l low (fun v _ => by
    have h := apart.filter (fun a => f a == v)
    have eq : ∀ a, a ∈ l.filter (fun a => f a == v) → f a = v :=
      fun a m => by simpa using (List.mem_filter.1 m).2
    match hl : l.filter (fun a => f a == v) with
    | [] => exact Nat.zero_le _
    | [_] => exact Nat.le_refl _
    | a :: b :: t =>
      rw [hl] at h eq
      exact absurd ((eq a (by simp)).trans (eq b (by simp)).symm)
        ((List.pairwise_cons.1 h).1 b (by simp)))
  rwa [sumTo_const,Nat.mul_one] at this

/-! ## Some of the bars

The proof removes bars one at a time. `Good M F C p` looks only at the bars in `F`. -/

section
variable {I : Type u} {M : Machine I} {F : List I} {C D : I → Nat → Prop} {o p q r p' q' : I → Nat}

/-- The bars in `F` stand on their tracks, in the box `C`, and obey the rules among themselves. -/
structure Good (M : Machine I) (F : List I) (C : I → Nat → Prop) (p : I → Nat) : Prop where
  low : ∀ i, i ∈ F → p i ≤ M.top i
  box : ∀ i, i ∈ F → C i (p i)
  fit : ∀ i j, i ∈ F → j ∈ F → i ≠ j → M.ok i j (p i) (p j)

/-- A play of the bars in `F` inside the box `C`. Other bars are ignored. -/
inductive Walk (M : Machine I) (F : List I) (C : I → Nat → Prop) : (I → Nat) → (I → Nat) → Prop where
  | stop {p q} : Good M F C p → (∀ j, j ∈ F → q j = p j) → Walk M F C p q
  | step {p q r i} : Good M F C p → i ∈ F → (q i = p i + 1 ∨ p i = q i + 1) →
      (∀ j, j ∈ F → j ≠ i → q j = p j) → Walk M F C q r → Walk M F C p r

theorem Good.same (h : Good M F C p) (e : ∀ j, j ∈ F → q j = p j) : Good M F C q where
  low i m := by rw [e i m]; exact h.low i m
  box i m := by rw [e i m]; exact h.box i m
  fit i j mi mj ne := by rw [e i mi,e j mj]; exact h.fit i j mi mj ne

theorem Walk.first (h : Walk M F C p q) : Good M F C p := by cases h <;> assumption

theorem Walk.last (h : Walk M F C p q) : Good M F C q := by
  induction h with
  | stop g e => exact g.same e
  | step _ _ _ _ _ ih => exact ih

theorem Walk.left (h : Walk M F C p q) (e : ∀ j, j ∈ F → p' j = p j) : Walk M F C p' q := by
  cases h with
  | stop g k => exact .stop (g.same e) fun j m => (k j m).trans (e j m).symm
  | step g m one rest w =>
    exact .step (g.same e) m (by rw [e _ m]; exact one)
      (fun j mj ne => (rest j mj ne).trans (e j mj).symm) w

theorem Walk.join (a : Walk M F C p q) (b : Walk M F C q r) : Walk M F C p r := by
  induction a with
  | stop _ e => exact b.left fun j m => (e j m).symm
  | step g m one rest _ ih => exact .step g m one rest (ih b)

theorem Walk.back (a : Walk M F C p q) : Walk M F C q p := by
  induction a with
  | stop g e => exact .stop (g.same e) fun j m => (e j m).symm
  | step g m one rest w ih =>
    exact ih.join (.step w.first m one.symm (fun j mj ne => (rest j mj ne).symm)
      (.stop g fun _ _ => rfl))

theorem Walk.right (h : Walk M F C p q) (e : ∀ j, j ∈ F → q' j = q j) : Walk M F C p q' :=
  (h.back.left e).back

theorem Good.mono (h : Good M F C p) (sub : ∀ i a, i ∈ F → a ≤ M.top i → C i a → D i a) :
    Good M F D p := ⟨h.low,fun i m => sub i _ m (h.low i m) (h.box i m),h.fit⟩

theorem Walk.mono (h : Walk M F C p q) (sub : ∀ i a, i ∈ F → a ≤ M.top i → C i a → D i a) :
    Walk M F D p q := by
  induction h with
  | stop g e => exact .stop (g.mono sub) e
  | step g m one rest _ ih => exact .step (g.mono sub) m one rest ih

/-- No box. -/
def Any : I → Nat → Prop := fun _ _ => True

/-- The poses `l` lie in the region of `o` and in the box `B`, and no two of them are joined
inside the box. -/
structure Apart (M : Machine I) (F : List I) (B : I → Nat → Prop) (o : I → Nat)
    (l : List (I → Nat)) : Prop where
  region : ∀ p, p ∈ l → Walk M F Any o p
  inside : ∀ p, p ∈ l → Good M F B p
  apart : l.Pairwise (fun p q => ¬ Walk M F B p q)

variable [DecidableEq I]

/-- What remains of a box for the other bars when bar `i` is held at `v`. -/
def hold (M : Machine I) (i : I) (v : Nat) (B : I → Nat → Prop) : I → Nat → Prop :=
  fun j a => B j a ∧ M.ok i j v a ∧ M.ok j i a v

theorem mem_erase (nd : F.Nodup) {i j : I} : j ∈ F.erase i ↔ j ≠ i ∧ j ∈ F := nd.mem_erase_iff

/-- Forgetting a bar keeps a region in one region. -/
theorem Walk.forget (nd : F.Nodup) (i : I) (h : Walk M F C p q) : Walk M (F.erase i) C p q := by
  have sub : ∀ {j}, j ∈ F.erase i → j ∈ F := fun m => ((mem_erase nd).1 m).2
  have good : ∀ {p}, Good M F C p → Good M (F.erase i) C p := fun g =>
    ⟨fun j m => g.low j (sub m),fun j m => g.box j (sub m),
      fun j k mj mk ne => g.fit j k (sub mj) (sub mk) ne⟩
  induction h with
  | stop g e => exact .stop (good g) fun j m => e j (sub m)
  | @step p q r i' g m one rest _ ih =>
    by_cases e : i' = i
    · subst e
      exact ih.left fun j mj => (rest j (sub mj) ((mem_erase nd).1 mj).1).symm
    · exact .step (good g) ((mem_erase nd).2 ⟨e,m⟩) one (fun j mj ne => rest j (sub mj) ne) ih

theorem Good.hold (nd : F.Nodup) {i : I} {v : Nat} (m : i ∈ F) (h : Good M F C p) (e : p i = v) :
    Good M (F.erase i) (hold M i v C) p where
  low j mj := h.low j ((mem_erase nd).1 mj).2
  box j mj := by
    have mj := (mem_erase nd).1 mj
    have a := h.fit i j m mj.2 (Ne.symm mj.1)
    have b := h.fit j i mj.2 m mj.1
    rw [e] at a b
    exact ⟨h.box j mj.2,a,b⟩
  fit j k mj mk ne := h.fit j k ((mem_erase nd).1 mj).2 ((mem_erase nd).1 mk).2 ne

theorem Good.unhold (nd : F.Nodup) {i : I} {v : Nat} (lv : v ≤ M.top i) (bv : C i v)
    (h : Good M (F.erase i) (BoxPieces.hold M i v C) p) : Good M F C (put i v p) where
  low j mj := by
    by_cases e : j = i
    · subst e; rw [put_same]; exact lv
    · rw [put_other e]; exact h.low j ((mem_erase nd).2 ⟨e,mj⟩)
  box j mj := by
    by_cases e : j = i
    · subst e; rw [put_same]; exact bv
    · rw [put_other e]; exact (h.box j ((mem_erase nd).2 ⟨e,mj⟩)).1
  fit j k mj mk ne := by
    by_cases ej : j = i
    · subst ej
      have ek : k ≠ j := Ne.symm ne
      rw [put_same,put_other ek]; exact (h.box k ((mem_erase nd).2 ⟨ek,mk⟩)).2.1
    · by_cases ek : k = i
      · subst ek
        rw [put_same,put_other ej]; exact (h.box j ((mem_erase nd).2 ⟨ej,mj⟩)).2.2
      · rw [put_other ej,put_other ek]
        exact h.fit j k ((mem_erase nd).2 ⟨ej,mj⟩) ((mem_erase nd).2 ⟨ek,mk⟩) ne

/-- A play of the other bars in the remaining box is a play of all bars with bar `i` at rest. -/
theorem Walk.unhold (nd : F.Nodup) {i : I} {v : Nat} (lv : v ≤ M.top i) (bv : C i v)
    (h : Walk M (F.erase i) (BoxPieces.hold M i v C) p q) :
    Walk M F C (put i v p) (put i v q) := by
  have same : ∀ {p q : I → Nat} {j}, (j ≠ i → q j = p j) → put i v q j = put i v p j := by
    intro p q j h
    by_cases e : j = i
    · subst e; rw [put_same,put_same]
    · rw [put_other e,put_other e]; exact h e
  induction h with
  | stop g e =>
    exact .stop (g.unhold nd lv bv) fun j mj => same fun ne => e j ((mem_erase nd).2 ⟨ne,mj⟩)
  | @step p q r i' g m one rest _ ih =>
    have m := (mem_erase nd).1 m
    refine .step (i := i') (g.unhold nd lv bv) m.2 ?_ ?_ ih
    · rw [put_other m.1,put_other m.1]; exact one
    · intro j mj ne
      exact same fun h => rest j ((mem_erase nd).2 ⟨h,mj⟩) ne

/-- The pieces at one place `v` of bar `i` are pieces of the machine without bar `i`. -/
theorem Apart.at_place {B : I → Nat → Prop} {l : List (I → Nat)} (nd : F.Nodup) {i : I} (m : i ∈ F)
    (h : Apart M F B o l) (v : Nat) :
    Apart M (F.erase i) (BoxPieces.hold M i v B) o (l.filter (fun p => p i == v)) := by
  have at_v : ∀ p, p ∈ l.filter (fun p => p i == v) → p ∈ l ∧ p i = v :=
    fun p mp => by simpa using List.mem_filter.1 mp
  refine ⟨fun p mp => (h.region p (at_v p mp).1).forget nd i,
    fun p mp => (h.inside p (at_v p mp).1).hold nd m (at_v p mp).2,?_⟩
  refine (h.apart.filter _).imp_of_mem ?_
  intro p q mp mq no w
  have hp := at_v p mp
  have hq := at_v q mq
  have g := h.inside p hp.1
  have w' := w.unhold nd (hp.2 ▸ g.low i m) (hp.2 ▸ g.box i m)
  have ep : put i v p = p := by rw [← hp.2]; exact put_self i p
  have eq : put i v q = q := by rw [← hq.2]; exact put_self i q
  rw [ep,eq] at w'
  exact no w'

omit [DecidableEq I] in
/-- A box without limits leaves one piece. -/
theorem Apart.one {B : I → Nat → Prop} {l : List (I → Nat)} (h : Apart M F B o l)
    (full : ∀ i a, i ∈ F → a ≤ M.top i → B i a) : l.length ≤ 1 := by
  match l, h with
  | [], _ => exact Nat.zero_le _
  | [_], _ => exact Nat.le_refl _
  | p :: q :: t, h =>
    exact absurd (((h.region p (by simp)).back.join (h.region q (by simp))).mono
      fun i a m la _ => full i a m la) ((List.pairwise_cons.1 h.apart).1 q (by simp))

/-- `c` bounds the number of pieces for all machines with `m` bars of at most `k` places. -/
def Bound (I : Type u) (k m c : Nat) : Prop :=
  ∀ (M : Machine I) (F : List I) (B : I → Nat → Prop) (o : I → Nat) (l : List (I → Nat)),
    F.Nodup → F.length = m → (∀ i, i ∈ F → M.top i < k) → Apart M F B o l → l.length ≤ c

omit [DecidableEq I] in
theorem bound_zero (k : Nat) : Bound I k 0 1 := by
  intro M F B o l _ len _ h
  have : F = [] := List.length_eq_zero.1 len
  subst this
  exact h.one fun i _ m => absurd m (List.not_mem_nil i)

omit [DecidableEq I] in
/-- On one bar the pieces are intervals with gaps between them. -/
theorem bound_one (k : Nat) : Bound I k 1 ((k+1)/2) := by
  intro M F B o l _ len low h
  match F, len with
  | [i], _ =>
    have mi : i ∈ [i] := by simp
    have apart : l.Pairwise (fun p q => p i / 2 ≠ q i / 2) := by
      refine h.apart.imp_of_mem ?_
      intro p q mp mq no e
      have gp := h.inside p mp
      have gq := h.inside q mq
      by_cases s : q i = p i
      · exact no (.stop gp fun j m => by rw [List.mem_singleton.1 m]; exact s)
      · exact no (.step (q := q) gp mi (by omega)
          (fun j m ne => absurd (List.mem_singleton.1 m) ne) (.stop gq fun _ _ => rfl))
    refine labels (fun p => p i / 2) _ l ?_ apart
    intro p m
    have := (h.inside p m).low i mi
    have := low i mi
    show p i / 2 < (k+1)/2
    omega

/-- One bar more costs a factor `k-1`: cut at a limited bar and forget it. -/
theorem bound_succ {k m c : Nat} (pos : 1 ≤ c) (two : 2 ≤ k) (h : Bound I k m c) :
    Bound I k (m+1) ((k-1)*c) := by
  intro M F B o l nd len low ap
  have big : c ≤ (k-1)*c := Nat.le_mul_of_pos_left c (by omega)
  by_cases full : ∀ i a, i ∈ F → a ≤ M.top i → B i a
  · have := ap.one full
    omega
  · have : ∃ i x, i ∈ F ∧ x ≤ M.top i ∧ ¬ B i x := by
      apply Classical.byContradiction
      intro no
      exact full fun i a mi la => Classical.byContradiction fun nb => no ⟨i,a,mi,la,nb⟩
    obtain ⟨i,x,mi,lx,nb⟩ := this
    have li := low i mi
    rw [← sumTo_skip c x k (by omega)]
    refine length_le_sum (fun p => p i) _ k l
      (fun p mp => by have := (ap.inside p mp).low i mi; show p i < k; omega) ?_
    intro v _
    by_cases e : v = x
    · rw [if_pos e]
      refine filter_none fun p mp hp => nb ?_
      have := (ap.inside p mp).box i mi
      rwa [hp,e] at this
    · rw [if_neg e]
      refine h M (F.erase i) _ o _ (nd.erase i) ?_ (fun j mj => low j ((mem_erase nd).1 mj).2)
        (ap.at_place nd mi v)
      rw [List.length_erase_of_mem mi,len]; rfl

theorem bound_pow {k a c : Nat} (pos : 1 ≤ c) (two : 2 ≤ k) (h : Bound I k a c) :
    ∀ m, Bound I k (a+m) (c*(k-1)^m)
  | 0 => by simpa using h
  | m+1 => by
    have := bound_succ (Nat.mul_pos pos (Nat.pos_pow_of_pos m (by omega : 0 < k-1))) two
      (bound_pow pos two h m)
    rwa [Nat.mul_left_comm,Nat.mul_comm (k-1),← Nat.pow_succ] at this

end

section
variable {I : Type u} {M : Machine I} {F : List I} {B C D : I → Nat → Prop} {o p q r p' q' : I → Nat}

/-! ## A box that limits only one bar -/

theorem sumTo_add (w z : Nat → Nat) : ∀ K, sumTo K (fun v => w v + z v) = sumTo K w + sumTo K z
  | 0 => rfl
  | K+1 => by rw [sumTo,sumTo_add w z K]; show _ = (sumTo K w + w K) + (sumTo K z + z K); omega

theorem sumTo_le {w z : Nat → Nat} : ∀ K, (∀ v, v < K → w v ≤ z v) → sumTo K w ≤ sumTo K z
  | 0, _ => Nat.le_refl _
  | K+1, h => Nat.add_le_add (sumTo_le K fun v hv => h v (by omega)) (h K (by omega))

theorem sumTo_mul (w : Nat → Nat) (c : Nat) : ∀ K, sumTo K (fun v => w v * c) = sumTo K w * c
  | 0 => (Nat.zero_mul c).symm
  | K+1 => by rw [sumTo,sumTo_mul w c K,sumTo,Nat.add_mul]

theorem sumTo_shift (w : Nat → Nat) : ∀ K, sumTo K (fun v => w (v+1)) + w 0 = sumTo K w + w K
  | 0 => rfl
  | K+1 => by have := sumTo_shift w K; simp only [sumTo]; omega

theorem sumTo_lower (w : Nat → Nat) : ∀ K, sumTo K (fun v => if v = 0 then 0 else w (v-1)) ≤ sumTo K w
  | 0 => Nat.le_refl _
  | 1 => by simp [sumTo]
  | K+2 => by
    have := sumTo_lower' (K+1)
    simp only [sumTo] at this ⊢
    simp at this ⊢
    omega
where
  sumTo_lower' : ∀ K, sumTo (K+1) (fun v => if v = 0 then 0 else w (v-1)) = sumTo K w
  | 0 => by simp [sumTo]
  | K+1 => by rw [sumTo,sumTo_lower' K,sumTo,if_neg (by omega)]; rfl

/-- At most two thirds of the places have an excluded place next to them and are not excluded. -/
theorem border_count (X : Nat → Prop) [DecidablePred X] (K : Nat) (hK : ¬ X K) :
    sumTo K (fun v => if ¬ X v ∧ (X (v+1) ∨ v ≠ 0 ∧ X (v-1)) then 1 else 0) ≤ 2*K/3 := by
  let b : Nat → Nat := fun v => if ¬ X v ∧ (X (v+1) ∨ v ≠ 0 ∧ X (v-1)) then 1 else 0
  let x : Nat → Nat := fun v => if X v then 1 else 0
  show sumTo K b ≤ _
  have one : sumTo K (fun v => b v + x v) ≤ sumTo K (fun _ => 1) := sumTo_le K fun v _ => by
    show (if _ then 1 else 0) + (if _ then 1 else 0) ≤ 1
    by_cases h : X v <;> simp [h]
    split <;> omega
  have two : sumTo K b ≤ sumTo K (fun v => x (v+1) + if v = 0 then 0 else x (v-1)) :=
    sumTo_le K fun v _ => by
      show (if _ then 1 else 0) ≤ (if _ then 1 else 0) + (if v = 0 then 0 else if _ then 1 else 0)
      by_cases h : X v <;> by_cases h1 : X (v+1) <;> by_cases h0 : v = 0 <;>
        by_cases h2 : X (v-1) <;> simp_all
  rw [sumTo_add,sumTo_const] at one
  rw [sumTo_add] at two
  have s := sumTo_shift x K
  have t := sumTo_lower x K
  have z : x K = 0 := if_neg hK
  have : sumTo K (fun v => x (v+1)) ≤ sumTo K x := by omega
  omega

/-- Where a play first leaves the box. -/
theorem Walk.exit (h : Walk M F Any p q) (gp : Good M F B p) (no : ¬ Walk M F B p q) :
    ∃ p' q' i, Walk M F B p p' ∧ Good M F Any q' ∧ i ∈ F ∧ (q' i = p' i + 1 ∨ p' i = q' i + 1) ∧
      ¬ B i (q' i) := by
  induction h with
  | stop _ e => exact absurd (.stop gp e) no
  | @step p q r i _ m one rest w ih =>
    by_cases b : B i (q i)
    · have gq : Good M F B q := by
        refine ⟨w.first.low,fun j mj => ?_,w.first.fit⟩
        by_cases e : j = i
        · subst e; exact b
        · rw [rest j mj e]; exact gp.box j mj
      obtain ⟨p',q',i',a,b,c,d,e⟩ := ih gq fun w' => no (.step gp m one rest w')
      exact ⟨p',q',i',.step gp m one rest a,b,c,d,e⟩
    · exact ⟨p,q,i,.stop gp fun _ _ => rfl,w.first,m,one,b⟩

variable [DecidableEq I]

/-- If the box limits only bar `i`, every piece touches a place next to an excluded one. -/
theorem one_limited {k m c : Nat} {l : List (I → Nat)} {i : I} (pos : 1 ≤ c) (two : 2 ≤ k)
    (h : Bound I k m c) (nd : F.Nodup) (len : F.length = m+1) (low : ∀ i, i ∈ F → M.top i < k)
    (ap : Apart M F B o l) (mi : i ∈ F)
    (only : ∀ j a, j ∈ F → j ≠ i → a ≤ M.top j → B j a) : l.length ≤ 2*k/3*c := by
  have h23 : 1 ≤ 2*k/3 := by omega
  by_cases small : l.length ≤ 1
  · exact Nat.le_trans small (Nat.mul_le_mul h23 pos)
  have ex : ∀ p, ∃ p', p ∈ l → Walk M F B p p' ∧ ∃ a, a ≤ M.top i ∧ (a = p' i + 1 ∨ p' i = a + 1) ∧
      ¬ B i a := by
    intro p
    by_cases mp : p ∈ l
    · have : ∃ q, q ∈ l ∧ ¬ Walk M F B p q := by
        apply Classical.byContradiction
        intro no
        have all : ∀ q, q ∈ l → Walk M F B p q := fun q mq =>
          Classical.byContradiction fun n => no ⟨q,mq,n⟩
        match l, small, ap, all with
        | [], s, _, _ => exact s (Nat.zero_le _)
        | [_], s, _, _ => exact s (Nat.le_refl _)
        | a :: b :: t, _, ap, all =>
          exact (List.pairwise_cons.1 ap.apart).1 b (by simp)
            ((all a (by simp)).back.join (all b (by simp)))
      obtain ⟨q,mq,no⟩ := this
      obtain ⟨p',q',j,w,g,mj,one,nb⟩ :=
        ((ap.region p mp).back.join (ap.region q mq)).exit (ap.inside p mp) no
      have e : j = i := Classical.byContradiction fun ne => nb (only j _ mj ne (g.low j mj))
      subst e
      exact ⟨p',fun _ => ⟨w,q' j,g.low j mj,one,nb⟩⟩
    · exact ⟨p,fun m => absurd m mp⟩
  let e : (I → Nat) → I → Nat := fun p => Classical.choose (ex p)
  have spec : ∀ p, p ∈ l → Walk M F B p (e p) ∧ ∃ a, a ≤ M.top i ∧
      (a = e p i + 1 ∨ e p i = a + 1) ∧ ¬ B i a := fun p => Classical.choose_spec (ex p)
  have ap' : Apart M F B o (l.map e) := by
    refine ⟨?_,?_,?_⟩
    · intro q mq
      obtain ⟨p,mp,rfl⟩ := List.mem_map.1 mq
      exact (ap.region p mp).join ((spec p mp).1.mono fun _ _ _ _ _ => trivial)
    · intro q mq
      obtain ⟨p,mp,rfl⟩ := List.mem_map.1 mq
      exact (spec p mp).1.last
    · have : l.Pairwise (fun p q => ¬ Walk M F B (e p) (e q)) := by
        refine ap.apart.imp_of_mem ?_
        intro p q mp mq no w
        exact no (((spec p mp).1.join w).join (spec q mq).1.back)
      exact List.pairwise_map.2 this
  have len' : (l.map e).length = l.length := List.length_map _ _
  rw [← len']
  let X : Nat → Prop := fun a => a ≤ M.top i ∧ ¬ B i a
  haveI : DecidablePred X := fun a => Classical.propDecidable _
  have li := low i mi
  have cnt := border_count X k (fun h => by have := h.1; omega)
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right c cnt)
  rw [← sumTo_mul]
  refine length_le_sum (fun p => p i) _ k (l.map e)
    (fun p mp => by have := (ap'.inside p mp).low i mi; show p i < k; omega) ?_
  intro v _
  have hv := ap'.at_place nd mi v
  have full := h M (F.erase i) _ o _ (nd.erase i) (by rw [List.length_erase_of_mem mi,len]; rfl)
    (fun j mj => low j ((mem_erase nd).1 mj).2) hv
  by_cases b : ¬ X v ∧ (X (v+1) ∨ v ≠ 0 ∧ X (v-1))
  · rw [if_pos b,Nat.one_mul]; exact full
  · rw [if_neg b,Nat.zero_mul]
    refine filter_none fun q mq hq => b ?_
    have gq := ap'.inside q mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.1 mq
    obtain ⟨a,la,one,nb⟩ := (spec p mp).2
    rw [hq] at one
    refine ⟨fun x => x.2 (hq ▸ gq.box i mi),?_⟩
    cases one with
    | inl h => exact .inl (h ▸ ⟨la,nb⟩)
    | inr h =>
      have e : v - 1 = a := by rw [h]; rfl
      have z : X (v-1) := by rw [e]; exact ⟨la,nb⟩
      exact .inr ⟨by rw [h]; exact Nat.succ_ne_zero a,z⟩

/-! ## Two bars with four places -/

/-- Two good poses that differ in at most one bar by at most one place are joined. -/
theorem near_join {i : I} (gp : Good M F B p) (gq : Good M F B q) (mi : i ∈ F)
    (near : q i = p i ∨ q i = p i + 1 ∨ p i = q i + 1) (rest : ∀ j, j ∈ F → j ≠ i → q j = p j) :
    Walk M F B p q := by
  by_cases s : q i = p i
  · exact .stop gp fun j m => by
      by_cases e : j = i
      · rw [e]; exact s
      · exact rest j m e
  · exact .step gp mi (by omega) rest (.stop gq fun _ _ => rfl)

/-- The three places other than `x`. Two neighbors get 1 and 2, the third place gets 0. -/
def spot (x v : Nat) : Nat :=
  if x = 0 then v-1 else if x = 1 then (if v = 0 then 0 else v-1)
  else if x = 2 then (if v = 3 then 0 else v+1) else v

/-- Five labels for the nine poses that are left. -/
def label (s t : Nat) : Nat :=
  if s = 0 then (if t = 0 then 0 else 1) else if t = 0 then 2 else t+2

theorem label_near : ∀ x y a b a' b' : Fin 4, a ≠ x → a' ≠ x → b ≠ y → b' ≠ y →
    label (spot x a) (spot y b) < 5 ∧
    (label (spot x a) (spot y b) = label (spot x a') (spot y b') →
      (b'.val = b.val ∧ (a'.val = a.val ∨ a'.val = a.val+1 ∨ a.val = a'.val+1)) ∨
      (a'.val = a.val ∧ (b'.val = b.val ∨ b'.val = b.val+1 ∨ b.val = b'.val+1))) := by
  decide

/-- Two bars with four places fall into at most five pieces. -/
theorem bound_five : Bound I 4 2 5 := by
  intro M F B o l nd len low ap
  match F, len with
  | [i,j], _ =>
  have mi : i ∈ [i,j] := by simp
  have mj : j ∈ [i,j] := by simp
  have ij : i ≠ j := by simpa using nd
  have cases : ∀ t, t ∈ [i,j] → t = i ∨ t = j := by simp
  have c1 : Bound I 4 1 2 := bound_one 4
  by_cases fi : ∀ a, a ≤ M.top i → B i a
  · have := one_limited (i := j) (by omega) (by omega) c1 nd rfl low ap mj
      (fun t a m ne la => by
        cases cases t m with
        | inl e => subst e; exact fi a la
        | inr e => exact absurd e ne)
    omega
  by_cases fj : ∀ a, a ≤ M.top j → B j a
  · have := one_limited (i := i) (by omega) (by omega) c1 nd rfl low ap mi
      (fun t a m ne la => by
        cases cases t m with
        | inr e => subst e; exact fj a la
        | inl e => exact absurd e ne)
    omega
  have pick : ∀ t, ¬ (∀ a, a ≤ M.top t → B t a) → ∃ x, x ≤ M.top t ∧ ¬ B t x := by
    intro t h
    apply Classical.byContradiction
    intro no
    exact h fun a la => Classical.byContradiction fun nb => no ⟨a,la,nb⟩
  obtain ⟨x,lx,nx⟩ := pick i fi
  obtain ⟨y,ly,ny⟩ := pick j fj
  have li := low i mi
  have lj := low j mj
  have key : ∀ p q, p ∈ l → q ∈ l → label (spot x (p i)) (spot y (p j)) < 5 ∧
      (label (spot x (p i)) (spot y (p j)) = label (spot x (q i)) (spot y (q j)) →
        Walk M [i,j] B p q) := by
    intro p q mp mq
    have gp := ap.inside p mp
    have gq := ap.inside q mq
    have pi := gp.low i mi
    have pj := gp.low j mj
    have qi := gq.low i mi
    have qj := gq.low j mj
    have ne : ∀ {t x} {r : I → Nat}, ¬ B t x → B t (r t) → r t ≠ x := fun n b e => n (e ▸ b)
    have := label_near ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨p i,by omega⟩ ⟨p j,by omega⟩ ⟨q i,by omega⟩
      ⟨q j,by omega⟩ (fun e => ne nx (gp.box i mi) (congrArg Fin.val e))
      (fun e => ne nx (gq.box i mi) (congrArg Fin.val e))
      (fun e => ne ny (gp.box j mj) (congrArg Fin.val e))
      (fun e => ne ny (gq.box j mj) (congrArg Fin.val e))
    refine ⟨this.1,fun e => ?_⟩
    cases this.2 e with
    | inl h =>
      refine near_join gp gq mi h.2 fun t m ne => ?_
      cases cases t m with
      | inl e => exact absurd e ne
      | inr e => subst e; exact h.1
    | inr h =>
      refine near_join gp gq mj h.2 fun t m ne => ?_
      cases cases t m with
      | inr e => exact absurd e ne
      | inl e => subst e; exact h.1
  have apart : l.Pairwise (fun p q =>
      label (spot x (p i)) (spot y (p j)) ≠ label (spot x (q i)) (spot y (q j))) := by
    refine ap.apart.imp_of_mem ?_
    intro p q mp mq no e
    exact no ((key p q mp mq).2 e)
  exact labels (fun p => label (spot x (p i)) (spot y (p j))) 5 l (fun p m => (key p p m m).1) apart

end

section
variable {n m k : Nat} {M : Machine (Fin n)} {B : Fin n → Nat → Prop} {o p q r : Fin n → Nat}

/-! ## Regions, boxes and pieces -/

/-- Every bar stands at a place that the box allows. -/
def InBox {I : Type u} (B : I → Nat → Prop) (p : I → Nat) : Prop := ∀ i, B i (p i)

/-- Any sequence of legal unit steps that stays in the box. -/
inductive Inside {I : Type u} (M : Machine I) (B : I → Nat → Prop) :
    (I → Nat) → (I → Nat) → Prop where
  | stop (p) : Inside M B p p
  | slide {p q r i} : M.Legal p → M.Legal q → InBox B p → InBox B q → Slide i p q →
      Inside M B q r → Inside M B p r

/-- The pose `p` belongs to the region of `o` and lies in the box. -/
structure Cut {I : Type u} (M : Machine I) (B : I → Nat → Prop) (o p : I → Nat) : Prop where
  legal : M.Legal p
  region : Steps M o p
  box : InBox B p

/-- The box cuts the region of `o` into exactly `c` pieces: there is a list of `c` poses, one from
every piece. No two of them are joined inside the box and every pose of the region in the box is
joined to one of them. -/
def Pieces {I : Type u} (M : Machine I) (B : I → Nat → Prop) (o : I → Nat) (c : Nat) : Prop :=
  ∃ l : List (I → Nat), l.length = c ∧ (∀ p, p ∈ l → Cut M B o p) ∧
    l.Pairwise (fun p q => ¬ Inside M B p q) ∧ ∀ q, Cut M B o q → ∃ p, p ∈ l ∧ Inside M B p q

/-- The box excludes at least one place of the machine. -/
def Limits {I : Type u} (M : Machine I) (B : I → Nat → Prop) : Prop :=
  ∃ i a, a ≤ M.top i ∧ ¬ B i a

theorem all_bars : ∀ n, ∃ F : List (Fin n), F.Nodup ∧ F.length = n ∧ ∀ i, i ∈ F
  | 0 => ⟨[],List.Pairwise.nil,rfl,fun i => i.elim0⟩
  | n+1 => by
    obtain ⟨F,nd,len,all⟩ := all_bars n
    refine ⟨Fin.last n :: F.map Fin.castSucc,List.pairwise_cons.2 ⟨?_,?_⟩,by simp [len],?_⟩
    · intro a m e
      obtain ⟨b,_,h⟩ := List.mem_map.1 m
      have eq := congrArg Fin.val (e.trans h.symm)
      have := b.isLt
      simp at eq
      omega
    · exact List.pairwise_map.2 (nd.imp fun ne e => ne (Fin.castSucc_inj.1 e))
    · intro i
      by_cases h : i.val = n
      · rw [show i = Fin.last n from Fin.ext h]; exact List.mem_cons_self _ _
      · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨i.val,by omega⟩,all _,rfl⟩)

theorem good_iff {F : List (Fin n)} (all : ∀ i, i ∈ F) :
    Good M F B p ↔ M.Legal p ∧ InBox B p :=
  ⟨fun g => ⟨⟨fun i => g.low i (all i),fun i j ne => g.fit i j (all i) (all j) ne⟩,
    fun i => g.box i (all i)⟩,
   fun h => ⟨fun i _ => h.1.low i,fun i _ => h.2 i,fun i j _ _ ne => h.1.fit i j ne⟩⟩

theorem walk_inside {F : List (Fin n)} (all : ∀ i, i ∈ F) (h : Walk M F B p q) :
    Inside M B p q := by
  induction h with
  | @stop p q _ e => rw [show q = p from funext fun j => e j (all j)]; exact .stop p
  | step g _ one rest w ih =>
    have a := (good_iff all).1 g
    have b := (good_iff all).1 w.first
    exact .slide a.1 b.1 a.2 b.2 ⟨one,fun j ne => rest j (all j) ne⟩ ih

theorem inside_walk {F : List (Fin n)} (all : ∀ i, i ∈ F) (h : Inside M B p q) (lp : M.Legal p)
    (bp : InBox B p) : Walk M F B p q := by
  induction h with
  | stop p => exact .stop ((good_iff all).2 ⟨lp,bp⟩) fun _ _ => rfl
  | slide _ lq _ bq s _ ih =>
    exact .step ((good_iff all).2 ⟨lp,bp⟩) (all _) s.one (fun j _ ne => s.rest j ne) (ih lq bq)

theorem steps_walk {F : List (Fin n)} (all : ∀ i, i ∈ F) (h : Steps M p q) (lq : M.Legal q) :
    Walk M F Any p q := by
  induction h with
  | stop p => exact .stop ((good_iff all).2 ⟨lq,fun _ => trivial⟩) fun _ _ => rfl
  | slide lp _ s _ ih =>
    exact .step ((good_iff all).2 ⟨lp,fun _ => trivial⟩) (all _) s.one
      (fun j _ ne => s.rest j ne) (ih lq)

theorem inside_back (h : Inside M B p q) (lp : M.Legal p) (bp : InBox B p) : Inside M B q p := by
  obtain ⟨F,_,_,all⟩ := all_bars n
  exact walk_inside all (inside_walk all h lp bp).back

theorem inside_join (a : Inside M B p q) (b : Inside M B q r) : Inside M B p r := by
  induction a with
  | stop => exact b
  | slide lp lq bp bq s _ ih => exact .slide lp lq bp bq s (ih b)

/-- From a bound on the steps of the proof to poses of a whole machine. -/
theorem use_bound {c : Nat} (h : Bound (Fin n) k n c) (low : ∀ i, M.top i < k)
    (l : List (Fin n → Nat)) (cut : ∀ p, p ∈ l → Cut M B o p)
    (apart : l.Pairwise (fun p q => ¬ Inside M B p q)) : l.length ≤ c := by
  obtain ⟨F,nd,len,all⟩ := all_bars n
  refine h M F B o l nd len (fun i _ => low i) ⟨?_,?_,?_⟩
  · exact fun p m => steps_walk all (cut p m).region (cut p m).legal
  · exact fun p m => (good_iff all).2 ⟨(cut p m).legal,(cut p m).box⟩
  · exact apart.imp fun no w => no (walk_inside all w)

/-- A list with one pose from every piece exists as soon as the lengths are bounded. -/
theorem pieces_grow {c : Nat} (bd : ∀ l : List (Fin n → Nat), (∀ p, p ∈ l → Cut M B o p) →
      l.Pairwise (fun p q => ¬ Inside M B p q) → l.length ≤ c) :
    ∀ d (l : List (Fin n → Nat)), c ≤ l.length + d → (∀ p, p ∈ l → Cut M B o p) →
      l.Pairwise (fun p q => ¬ Inside M B p q) → ∃ e, l.length ≤ e ∧ Pieces M B o e := by
  have more : ∀ l : List (Fin n → Nat), (∀ p, p ∈ l → Cut M B o p) →
      l.Pairwise (fun p q => ¬ Inside M B p q) →
      (¬ ∀ q, Cut M B o q → ∃ p, p ∈ l ∧ Inside M B p q) →
      ∃ q, (∀ p, p ∈ q :: l → Cut M B o p) ∧
        (q :: l).Pairwise (fun p q => ¬ Inside M B p q) := by
    intro l cut apart no
    have : ∃ q, Cut M B o q ∧ ∀ p, p ∈ l → ¬ Inside M B p q := by
      apply Classical.byContradiction
      intro none
      exact no fun q cq => Classical.byContradiction fun h =>
        none ⟨q,cq,fun p mp w => h ⟨p,mp,w⟩⟩
    obtain ⟨q,cq,far⟩ := this
    refine ⟨q,?_,List.pairwise_cons.2 ⟨fun p mp w => far p mp (inside_back w cq.legal cq.box),apart⟩⟩
    intro p mp
    cases List.mem_cons.1 mp with
    | inl e => subst e; exact cq
    | inr m => exact cut p m
  intro d
  induction d with
  | zero =>
    intro l big cut apart
    refine ⟨l.length,Nat.le_refl _,l,rfl,cut,apart,Classical.byContradiction fun no => ?_⟩
    obtain ⟨q,cut',apart'⟩ := more l cut apart no
    have := bd _ cut' apart'
    simp at this
    omega
  | succ d ih =>
    intro l big cut apart
    by_cases full : ∀ q, Cut M B o q → ∃ p, p ∈ l ∧ Inside M B p q
    · exact ⟨l.length,Nat.le_refl _,l,rfl,cut,apart,full⟩
    · obtain ⟨q,cut',apart'⟩ := more l cut apart full
      obtain ⟨e,le,h⟩ := ih (q :: l) (by simp; omega) cut' apart'
      simp at le
      exact ⟨e,by omega,h⟩

/-- Poses that are pairwise not joined are at most as many as the pieces. -/
theorem apart_le_pieces {c : Nat} (h : Pieces M B o c) (l : List (Fin n → Nat))
    (cut : ∀ p, p ∈ l → Cut M B o p) (apart : l.Pairwise (fun p q => ¬ Inside M B p q)) :
    l.length ≤ c := by
  obtain ⟨t,len,cut',_,full⟩ := h
  have pick : ∀ q, ∃ i, q ∈ l → ∃ h : i < t.length, Inside M B t[i] q := by
    intro q
    by_cases mq : q ∈ l
    · obtain ⟨p,mp,w⟩ := full q (cut q mq)
      obtain ⟨i,hi,e⟩ := List.getElem_of_mem mp
      exact ⟨i,fun _ => ⟨hi,e ▸ w⟩⟩
    · exact ⟨0,fun m => absurd m mq⟩
  have spec := fun q => Classical.choose_spec (pick q)
  have ap : l.Pairwise (fun p q => Classical.choose (pick p) ≠ Classical.choose (pick q)) := by
    refine apart.imp_of_mem ?_
    intro p q mp mq no e
    obtain ⟨hi,wp⟩ := spec p mp
    obtain ⟨hj,wq⟩ := spec q mq
    have c := cut' _ (List.getElem_mem _ _ hi)
    refine no (inside_join (inside_back wp c.legal c.box) ?_)
    have same : ∀ a b (ha : a < t.length) (hb : b < t.length), a = b → t[a] = t[b] := by
      intro a b ha hb e; subst e; rfl
    rw [same _ _ hi hj e]; exact wq
  have := labels (fun q => Classical.choose (pick q)) t.length l (fun q mq => (spec q mq).1) ap
  omega

/-- The number of pieces is well defined. -/
theorem pieces_unique {c d : Nat} (h : Pieces M B o c) (k : Pieces M B o d) : c = d := by
  obtain ⟨l,rfl,cut,apart,_⟩ := id h
  obtain ⟨t,rfl,cut',apart',_⟩ := id k
  exact Nat.le_antisymm (apart_le_pieces k l cut apart) (apart_le_pieces h t cut' apart')

theorem pieces_le {c d : Nat} (h : Bound (Fin n) k n c) (low : ∀ i, M.top i < k)
    (p : Pieces M B o d) : d ≤ c := by
  obtain ⟨l,rfl,cut,apart,_⟩ := p
  exact use_bound h low l cut apart

end

/-! ## Many pieces -/

/-- `c` poses of one region that no play inside the box joins, for some machine with `n` bars of
exactly `k` places each and some box that excludes a place. So this region falls into at least `c`
pieces. -/
def Reach (k n c : Nat) : Prop :=
  ∃ (M : Machine (Fin n)) (B : Fin n → Nat → Prop) (o : Fin n → Nat) (l : List (Fin n → Nat)),
    (∀ i, M.top i + 1 = k) ∧ Limits M B ∧ (∀ p, p ∈ l → Cut M B o p) ∧
    l.Pairwise (fun p q => ¬ Inside M B p q) ∧ l.length = c

section
variable {n m k : Nat}

/-- Two rows of bars side by side. -/
def glue (p : Fin n → Nat) (q : Fin m → Nat) : Fin (n+m) → Nat :=
  fun i => if h : i.val < n then p ⟨i.val,h⟩ else q ⟨i.val-n,by omega⟩

def left (i : Fin n) : Fin (n+m) := ⟨i.val,by omega⟩
def right (i : Fin m) : Fin (n+m) := ⟨n+i.val,by omega⟩

theorem side (i : Fin (n+m)) : (∃ j : Fin n, i = left j) ∨ ∃ j : Fin m, i = right j := by
  by_cases h : i.val < n
  · exact .inl ⟨⟨i.val,h⟩,rfl⟩
  · exact .inr ⟨⟨i.val-n,by omega⟩,Fin.ext (by show i.val = n+(i.val-n); omega)⟩

@[simp] theorem glue_left (p : Fin n → Nat) (q : Fin m → Nat) (i : Fin n) :
    glue p q (left i) = p i := dif_pos i.isLt

@[simp] theorem glue_right (p : Fin n → Nat) (q : Fin m → Nat) (i : Fin m) :
    glue p q (right i) = q i := by
  have : ¬ (right i : Fin (n+m)).val < n := by show ¬ n+i.val < n; omega
  rw [glue,dif_neg this]
  congr 1
  exact Fin.ext (by show n+i.val-n = i.val; omega)

theorem left_right (i : Fin n) (j : Fin m) : left i ≠ right j := fun e => by
  have : i.val = n+j.val := congrArg Fin.val e
  omega

theorem left_inj {i j : Fin n} (h : (left i : Fin (n+m)) = left j) : i = j := by
  have : (left i : Fin (n+m)).val = (left j : Fin (n+m)).val := congrArg Fin.val h
  exact Fin.ext this

theorem right_inj {i j : Fin m} (h : (right i : Fin (n+m)) = right j) : i = j := by
  have : (right i : Fin (n+m)).val = (right j : Fin (n+m)).val := congrArg Fin.val h
  have : n+i.val = n+j.val := this
  exact Fin.ext (by omega)

/-- Two machines side by side that do not touch. -/
def beside (M : Machine (Fin n)) (N : Machine (Fin m)) : Machine (Fin (n+m)) where
  top := glue M.top N.top
  ok i j a b := (∀ s t, i = left s → j = left t → M.ok s t a b) ∧
    (∀ s t, i = right s → j = right t → N.ok s t a b)

def both (B : Fin n → Nat → Prop) (C : Fin m → Nat → Prop) : Fin (n+m) → Nat → Prop :=
  fun i a => (∀ s, i = left s → B s a) ∧ ∀ s, i = right s → C s a

variable {M : Machine (Fin n)} {N : Machine (Fin m)} {B : Fin n → Nat → Prop}
  {C : Fin m → Nat → Prop} {p p' : Fin n → Nat} {q q' : Fin m → Nat}

theorem beside_legal : (beside M N).Legal (glue p q) ↔ M.Legal p ∧ N.Legal q := by
  constructor
  · intro h
    refine ⟨⟨fun i => ?_,fun i j ne => ?_⟩,⟨fun i => ?_,fun i j ne => ?_⟩⟩
    · have := h.low (left i); simpa [beside] using this
    · have := (h.fit (left i) (left j) (fun e => ne (left_inj e))).1 i j rfl rfl
      simpa using this
    · have := h.low (right i); simpa [beside] using this
    · have := (h.fit (right i) (right j) (fun e => ne (right_inj e))).2 i j rfl rfl
      simpa using this
  · intro h
    refine ⟨fun i => ?_,fun i j ne => ⟨?_,?_⟩⟩
    · cases side i with
      | inl e => obtain ⟨s,rfl⟩ := e; simpa [beside] using h.1.low s
      | inr e => obtain ⟨s,rfl⟩ := e; simpa [beside] using h.2.low s
    · intro s t es et
      subst es; subst et
      simpa using h.1.fit s t (fun e => ne (e ▸ rfl))
    · intro s t es et
      subst es; subst et
      simpa using h.2.fit s t (fun e => ne (e ▸ rfl))

theorem both_box : InBox (both B C) (glue p q) ↔ InBox B p ∧ InBox C q := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i => ?_⟩
    · have := (h (left i)).1 i rfl; simpa using this
    · have := (h (right i)).2 i rfl; simpa using this
  · intro h i
    refine ⟨fun s e => ?_,fun s e => ?_⟩
    · subst e; simpa using h.1 s
    · subst e; simpa using h.2 s

theorem glue_slide_left {i : Fin n} (s : Slide i p p') : Slide (left i) (glue p q) (glue p' q) where
  one := by simpa using s.one
  rest j ne := by
    cases side j with
    | inl e => obtain ⟨t,rfl⟩ := e; simpa using s.rest t (fun e => ne (e ▸ rfl))
    | inr e => obtain ⟨t,rfl⟩ := e; simp

theorem glue_slide_right {i : Fin m} (s : Slide i q q') : Slide (right i) (glue p q) (glue p q') where
  one := by simpa using s.one
  rest j ne := by
    cases side j with
    | inr e => obtain ⟨t,rfl⟩ := e; simpa using s.rest t (fun e => ne (e ▸ rfl))
    | inl e => obtain ⟨t,rfl⟩ := e; simp

theorem steps_trans {I : Type u} {M : Machine I} {p q r : I → Nat} (a : Steps M p q)
    (b : Steps M q r) : Steps M p r := by
  induction a with
  | stop => exact b
  | slide lp lq s _ ih => exact .slide lp lq s (ih b)

theorem steps_left (lq : N.Legal q) (h : Steps M p p') :
    Steps (beside M N) (glue p q) (glue p' q) := by
  induction h with
  | stop => exact .stop _
  | slide a b s _ ih =>
    exact .slide (beside_legal.2 ⟨a,lq⟩) (beside_legal.2 ⟨b,lq⟩) (glue_slide_left s) ih

theorem steps_right (lp : M.Legal p) (h : Steps N q q') :
    Steps (beside M N) (glue p q) (glue p q') := by
  induction h with
  | stop => exact .stop _
  | slide a b s _ ih =>
    exact .slide (beside_legal.2 ⟨lp,a⟩) (beside_legal.2 ⟨lp,b⟩) (glue_slide_right s) ih

theorem glue_parts (r : Fin (n+m) → Nat) :
    r = glue (fun i => r (left i)) (fun i => r (right i)) := by
  funext i
  cases side i with
  | inl e => obtain ⟨t,rfl⟩ := e; simp
  | inr e => obtain ⟨t,rfl⟩ := e; simp

/-- A play inside both boxes is a play of each machine inside its box. -/
theorem inside_parts {r s : Fin (n+m) → Nat} (h : Inside (beside M N) (both B C) r s) :
    Inside M B (fun i => r (left i)) (fun i => s (left i)) ∧
    Inside N C (fun i => r (right i)) (fun i => s (right i)) := by
  induction h with
  | stop => exact ⟨.stop _,.stop _⟩
  | @slide p q r i lp lq bp bq s _ ih =>
    rw [glue_parts p] at lp bp
    rw [glue_parts q] at lq bq
    have lp := beside_legal.1 lp
    have lq := beside_legal.1 lq
    have bp := both_box.1 bp
    have bq := both_box.1 bq
    cases side i with
    | inl e =>
      obtain ⟨t,rfl⟩ := e
      have same : (fun i => p (right i)) = fun i => q (right i) :=
        funext fun j => (s.rest (right j) (Ne.symm (left_right t j))).symm
      refine ⟨.slide (i := t) lp.1 lq.1 bp.1 bq.1 ⟨s.one,fun j ne => s.rest (left j) fun e => ne (left_inj e)⟩ ih.1,?_⟩
      rw [same]; exact ih.2
    | inr e =>
      obtain ⟨t,rfl⟩ := e
      have same : (fun i => p (left i)) = fun i => q (left i) :=
        funext fun j => (s.rest (left j) (left_right j t)).symm
      refine ⟨?_,.slide (i := t) lp.2 lq.2 bp.2 bq.2 ⟨s.one,fun j ne => s.rest (right j) fun e => ne (right_inj e)⟩ ih.2⟩
      rw [same]; exact ih.1

/-- All poses made from a pose of the first list and a pose of the second. -/
def pairs (l : List (Fin n → Nat)) (t : List (Fin m → Nat)) : List (Fin (n+m) → Nat) :=
  match l with
  | [] => []
  | p :: l => t.map (glue p) ++ pairs l t

theorem pairs_length (t : List (Fin m → Nat)) : ∀ l : List (Fin n → Nat),
    (pairs l t).length = l.length * t.length
  | [] => by simp [pairs]
  | p :: l => by
    rw [pairs,List.length_append,pairs_length t l,List.length_map,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

theorem mem_pairs {t : List (Fin m → Nat)} {r : Fin (n+m) → Nat} : ∀ {l : List (Fin n → Nat)},
    r ∈ pairs l t → ∃ p q, p ∈ l ∧ q ∈ t ∧ r = glue p q
  | [], h => absurd h (List.not_mem_nil _)
  | p :: l, h => by
    cases List.mem_append.1 h with
    | inl h => obtain ⟨q,mq,e⟩ := List.mem_map.1 h; exact ⟨p,q,by simp,mq,e.symm⟩
    | inr h =>
      obtain ⟨p',q,mp,mq,e⟩ := mem_pairs h
      exact ⟨p',q,List.mem_cons_of_mem _ mp,mq,e⟩

theorem glue_inside (h : Inside (beside M N) (both B C) (glue p q) (glue p' q')) :
    Inside M B p p' ∧ Inside N C q q' := by
  have := inside_parts h
  simpa using this

/-- Machines side by side multiply their pieces. -/
theorem reach_mul {a b : Nat} (h : Reach k n a) (g : Reach k m b) : Reach k (n+m) (a*b) := by
  obtain ⟨M,B,o,l,tM,⟨i,x,lx,nx⟩,cl,al,rfl⟩ := h
  obtain ⟨N,C,w,t,tN,_,ct,at',rfl⟩ := g
  refine ⟨beside M N,both B C,glue o w,pairs l t,?_,⟨left i,x,?_,fun h => nx (h.1 i rfl)⟩,?_,?_,
    pairs_length t l⟩
  · intro i
    cases side i with
    | inl e => obtain ⟨s,rfl⟩ := e; simpa [beside] using tM s
    | inr e => obtain ⟨s,rfl⟩ := e; simpa [beside] using tN s
  · simpa [beside] using lx
  · intro r mr
    obtain ⟨p,q,mp,mq,rfl⟩ := mem_pairs mr
    have cp := cl p mp
    have cq := ct q mq
    refine ⟨beside_legal.2 ⟨cp.legal,cq.legal⟩,?_,both_box.2 ⟨cp.box,cq.box⟩⟩
    have lw : N.Legal w := by
      cases cq.region with
      | stop => exact cq.legal
      | slide h _ _ _ => exact h
    exact steps_trans (steps_left lw cp.region) (steps_right cp.legal cq.region)
  · clear cl lx nx
    induction l with
    | nil => exact List.Pairwise.nil
    | cons p l ih =>
      have al := List.pairwise_cons.1 al
      refine List.pairwise_append.2 ⟨?_,ih al.2,?_⟩
      · exact List.pairwise_map.2 (at'.imp fun no h => no (glue_inside h).2)
      · intro r mr s ms h
        obtain ⟨q,_,rfl⟩ := List.mem_map.1 mr
        obtain ⟨p',q',mp,_,rfl⟩ := mem_pairs ms
        exact al.1 p' mp (glue_inside h).1

theorem reach_pow {c : Nat} (h : Reach k n c) : ∀ a, Reach k (n*(a+1)) (c^(a+1))
  | 0 => by simpa using h
  | a+1 => by
    have := reach_mul (reach_pow h a) h
    rwa [← Nat.pow_succ,← Nat.mul_succ] at this

/-! ## The free machine -/

/-- `n` bars with `k+1` places that never touch. -/
def free (n k : Nat) : Machine (Fin n) where
  top _ := k
  ok _ _ _ _ := True

/-- Every bar is kept on its even places. For three places this keeps every bar off the middle. -/
def evens (n : Nat) : Fin n → Nat → Prop := fun _ a => a % 2 = 0

theorem free_legal {p : Fin n → Nat} : (free n k).Legal p ↔ ∀ i, p i ≤ k :=
  ⟨fun h => h.low,fun h => ⟨h,fun _ _ _ => trivial⟩⟩

/-- In the free machine every pose can be reached from all bars at 0. -/
theorem free_region (p : Fin n → Nat) (low : ∀ i, p i ≤ k) : Steps (free n k) (fun _ => 0) p := by
  have one : ∀ (i : Fin n) (a : Nat) (q : Fin n → Nat), a ≤ k → (∀ j, q j ≤ k) →
      Steps (free n k) (put i 0 q) (put i a q) := by
    intro i a q la lq
    have leg : ∀ b, b ≤ k → (free n k).Legal (put i b q) := by
      intro b lb
      refine free_legal.2 fun j => ?_
      by_cases e : j = i
      · rw [e,put_same]; exact lb
      · rw [put_other e]; exact lq j
    induction a with
    | zero => exact .stop _
    | succ a ih =>
      exact steps_trans (ih (by omega)) (.slide (i := i) (leg a (by omega)) (leg (a+1) la)
        (put_slide (.inl rfl) q) (.stop _))
  have all : ∀ m, m ≤ n → Steps (free n k) (fun _ => 0) (fun i => if i.val < m then p i else 0) := by
    intro m
    induction m with
    | zero => intro _; simp; exact .stop _
    | succ m ih =>
      intro hm
      refine steps_trans (ih (by omega)) ?_
      have := one ⟨m,by omega⟩ (p ⟨m,by omega⟩) (fun i => if i.val < m then p i else 0) (low _)
        (fun j => by show (if j.val < m then p j else 0) ≤ k; have := low j; split <;> omega)
      have e1 : put ⟨m,by omega⟩ 0 (fun i : Fin n => if i.val < m then p i else 0) =
          fun i => if i.val < m then p i else 0 := by
        funext j
        by_cases e : j = ⟨m,by omega⟩
        · rw [e,put_same]; simp
        · rw [put_other e]
      have e2 : put ⟨m,by omega⟩ (p ⟨m,by omega⟩) (fun i : Fin n => if i.val < m then p i else 0) =
          fun i => if i.val < m+1 then p i else 0 := by
        funext j
        by_cases e : j = ⟨m,by omega⟩
        · rw [e,put_same]; simp
        · have ne : j.val ≠ m := fun h => e (Fin.ext h)
          rw [put_other e]
          by_cases h : j.val < m
          · rw [if_pos h,if_pos (by omega)]
          · rw [if_neg h,if_neg (by omega)]
      rwa [e1,e2] at this
  have := all n (Nat.le_refl _)
  simpa using this

/-- Between even places there is no step inside the box. -/
theorem evens_stuck {M : Machine (Fin n)} {p q : Fin n → Nat} (h : Inside M (evens n) p q) :
    p = q := by
  cases h with
  | stop => rfl
  | @slide _ q _ i _ _ bp bq s _ =>
    have a : p i % 2 = 0 := bp i
    have b : q i % 2 = 0 := bq i
    have := s.one
    omega

/-- All ways to put `n` bars on the places `0, 2, ..., 2(s-1)`. -/
def evenPoses (s : Nat) : (n : Nat) → List (Fin n → Nat)
  | 0 => [fun _ => 0]
  | n+1 => pairs (n := n) (m := 1) (evenPoses s n) ((List.range s).map fun a _ => 2*a)

theorem pairs_distinct {t : List (Fin m → Nat)} (nt : t.Nodup) : ∀ {l : List (Fin n → Nat)},
    l.Nodup → (pairs l t).Nodup
  | [], _ => List.Pairwise.nil
  | p :: l, h => by
    have h := List.pairwise_cons.1 h
    have parts : ∀ {p p' : Fin n → Nat} {q q' : Fin m → Nat}, glue p q = glue p' q' →
        p = p' ∧ q = q' := fun e =>
      ⟨funext fun i => by have := congrFun e (left i); simpa using this,
        funext fun i => by have := congrFun e (right i); simpa using this⟩
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (nt.imp fun ne e => ne (parts e).2),
      pairs_distinct nt h.2,?_⟩
    intro r mr s ms e
    obtain ⟨q,_,rfl⟩ := List.mem_map.1 mr
    obtain ⟨p',q',mp,_,rfl⟩ := mem_pairs ms
    exact h.1 p' mp (parts e).1

theorem pairs_all {t : List (Fin m → Nat)} {p : Fin n → Nat} {q : Fin m → Nat} (mq : q ∈ t) :
    ∀ {l : List (Fin n → Nat)}, p ∈ l → glue p q ∈ pairs l t
  | p' :: l, h => by
    cases List.mem_cons.1 h with
    | inl e => subst e; exact List.mem_append.2 (.inl (List.mem_map.2 ⟨q,mq,rfl⟩))
    | inr h => exact List.mem_append.2 (.inr (pairs_all mq h))

theorem range_nodup (s : Nat) : (List.range s).Nodup := List.nodup_range s

theorem evenPoses_spec (s : Nat) : ∀ n, (evenPoses s n).length = s^n ∧ (evenPoses s n).Nodup ∧
    ∀ p : Fin n → Nat, p ∈ evenPoses s n ↔ ∀ i, p i % 2 = 0 ∧ p i / 2 < s
  | 0 => ⟨rfl,by simp [evenPoses],fun p => ⟨fun _ i => i.elim0,fun _ => by
      rw [show p = fun _ => 0 from funext fun i => i.elim0]; simp [evenPoses]⟩⟩
  | n+1 => by
    obtain ⟨len,nd,all⟩ := evenPoses_spec s n
    have nt : ((List.range s).map fun a (_ : Fin 1) => 2*a).Nodup :=
      List.pairwise_map.2 ((range_nodup s).imp fun ne e => ne (by
        have := congrFun e ⟨0,by omega⟩; have : 2*_ = 2*_ := this; omega))
    refine ⟨?_,pairs_distinct nt nd,fun p => ⟨fun h => ?_,fun h => ?_⟩⟩
    · rw [evenPoses,pairs_length,len,List.length_map,List.length_range,Nat.pow_succ]
    · obtain ⟨a,b,ma,mb,rfl⟩ := mem_pairs h
      obtain ⟨c,mc,rfl⟩ := List.mem_map.1 mb
      have mc := List.mem_range.1 mc
      intro i
      cases side (n := n) (m := 1) i with
      | inl e => obtain ⟨j,rfl⟩ := e; rw [glue_left]; exact (all a).1 ma j
      | inr e => obtain ⟨j,rfl⟩ := e; rw [glue_right]; omega
    · rw [glue_parts (n := n) (m := 1) p]
      refine pairs_all (List.mem_map.2 ⟨p (right ⟨0,by omega⟩) / 2,
        List.mem_range.2 (h _).2,?_⟩) ((all _).2 fun i => h _)
      funext i
      have := (h (right ⟨0,by omega⟩)).1
      rw [show i = ⟨0,by omega⟩ from Fin.ext (by omega)]
      omega

/-- The free machine with `k+1` places per bar, cut down to the even places, falls into exactly
`⌈(k+1)/2⌉^n` pieces. -/
theorem free_pieces (n k : Nat) :
    Pieces (free n k) (evens n) (fun _ => 0) ((k/2+1)^n) := by
  obtain ⟨len,nd,all⟩ := evenPoses_spec (k/2+1) n
  refine ⟨evenPoses (k/2+1) n,len,?_,?_,?_⟩
  · intro p mp
    have h := (all p).1 mp
    have low : ∀ i, p i ≤ k := fun i => by have := h i; omega
    exact ⟨free_legal.2 low,free_region p low,fun i => (h i).1⟩
  · exact nd.imp fun ne h => ne (evens_stuck h)
  · intro q cq
    refine ⟨q,(all q).2 fun i => ⟨cq.box i,?_⟩,.stop q⟩
    have := cq.legal.low i
    have : q i ≤ k := this
    omega

end

/-! ## Machines given by a list of forbidden pairs

A pose is written as a list of numbers. The checks below are finite and run in the kernel. -/

/-- The machine with `k` places per bar and a list of forbidden pairs. The entry `(i,a,j,b)` says
that bar `i` at `a` and bar `j` at `b` do not occur together. -/
def ruled (n k : Nat) (bad : List (Nat × Nat × Nat × Nat)) : Machine (Fin n) where
  top _ := k-1
  ok i j a b := (i.val,a,j.val,b) ∉ bad ∧ (j.val,b,i.val,a) ∉ bad

/-- The box that excludes the listed places, given as pairs of a bar and a place. -/
def without (n : Nat) (off : List (Nat × Nat)) : Fin n → Nat → Prop := fun i a => (i.val,a) ∉ off

/-- The pose written in a list. -/
def pose (n : Nat) (x : List Nat) : Fin n → Nat := fun i => x.getD i.val 0

/-- All lists of length `n` with entries below `k`. -/
def words (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (List.range k).bind fun a => (words k n).map (a :: ·)

def legalB (bad : List (Nat × Nat × Nat × Nat)) (x : List Nat) : Bool :=
  bad.all fun c => !(x.getD c.1 0 == c.2.1 && x.getD c.2.2.1 0 == c.2.2.2)

def boxB (off : List (Nat × Nat)) (x : List Nat) : Bool := off.all fun c => !(x.getD c.1 0 == c.2)

/-- The sum of the distances of the bars. -/
def dist : List Nat → List Nat → Nat
  | a :: x, b :: y => (a-b) + (b-a) + dist x y
  | _, _ => 0

/-- Every new pose is one step from an earlier one. -/
def grows (bad : List (Nat × Nat × Nat × Nat)) (ws : List (List Nat)) :
    List (List Nat) → List (List Nat) → Bool
  | _, [] => true
  | old, x :: t => ws.contains x && legalB bad x && old.any (fun y => dist y x == 1) &&
      grows bad ws (x :: old) t

/-- A name for the piece of a pose: itself, unless the list `same` names another pose. -/
def name (same : List (List Nat × List Nat)) (x : List Nat) : List Nat := (same.lookup x).getD x

/-- The whole check. `o` is the start, `track` lists poses of its region and `same` renames
poses so that every step inside the box keeps the name. -/
def check (n k : Nat) (bad : List (Nat × Nat × Nat × Nat)) (off : List (Nat × Nat)) (o : List Nat)
    (track : List (List Nat)) (marks : List (List Nat)) (same : List (List Nat × List Nat)) : Bool :=
  let ws := words k n
  let inner := ws.filter fun x => legalB bad x && boxB off x
  bad.all (fun c => decide (c.1 < n ∧ c.2.2.1 < n ∧ c.1 ≠ c.2.2.1)) &&
  ws.contains o && legalB bad o && grows bad ws [o] track &&
  marks.all (fun x => (o :: track).contains x && boxB off x) &&
  decide ((marks.map (name same)).Nodup) &&
  off.any (fun c => decide (c.1 < n ∧ c.2 < k)) &&
  off.all (fun c => decide (c.1 < n)) &&
  inner.all fun x => inner.all fun y => !(dist x y == 1) || name same x == name same y

theorem contains_mem {l : List (List Nat)} {x : List Nat} : l.contains x = true ↔ x ∈ l :=
  List.elem_iff

theorem getD_big {x : List Nat} {j : Nat} (h : x.length ≤ j) : x.getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem mem_words {k : Nat} : ∀ {n : Nat} {x : List Nat}, x ∈ words k n ↔
    x.length = n ∧ ∀ i, i < n → x.getD i 0 < k
  | 0, x => by
    constructor
    · intro h; rw [List.mem_singleton.1 h]; exact ⟨rfl,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · intro h; rw [List.length_eq_zero.1 h.1]; exact List.mem_singleton.2 rfl
  | n+1, x => by
    constructor
    · intro h
      obtain ⟨a,ma,h⟩ := List.mem_bind.1 h
      obtain ⟨y,my,rfl⟩ := List.mem_map.1 h
      have ih := mem_words.1 my
      refine ⟨by simp [ih.1],fun i hi => ?_⟩
      cases i with
      | zero => simpa using List.mem_range.1 ma
      | succ i => simpa using ih.2 i (by omega)
    · intro h
      match x, h with
      | [], h => exact absurd h.1 (by simp)
      | a :: y, h =>
        refine List.mem_bind.2 ⟨a,List.mem_range.2 (by simpa using h.2 0 (by omega)),
          List.mem_map.2 ⟨y,mem_words.2 ⟨by simpa using h.1,fun i hi => ?_⟩,rfl⟩⟩
        simpa using h.2 (i+1) (by omega)

theorem dist_zero : ∀ {x y : List Nat}, x.length = y.length → (dist x y = 0 ↔ x = y)
  | [], [], _ => by simp [dist]
  | a :: x, b :: y, h => by
    have ih := dist_zero (x := x) (y := y) (by simpa using h)
    rw [dist]
    constructor
    · intro e; rw [show a = b by omega,ih.1 (by omega)]
    · intro e; injection e with e f; have := ih.2 f; omega
  | [], b :: y, h => by simp at h
  | a :: x, [], h => by simp at h

theorem dist_one : ∀ {x y : List Nat}, x.length = y.length → (dist x y = 1 ↔
    ∃ i, i < x.length ∧ (y.getD i 0 = x.getD i 0 + 1 ∨ x.getD i 0 = y.getD i 0 + 1) ∧
      ∀ j, j ≠ i → y.getD j 0 = x.getD j 0)
  | [], [], _ => by simp [dist]
  | a :: x, b :: y, h => by
    have h : x.length = y.length := by simpa using h
    have ih := dist_one h
    rw [dist]
    constructor
    · intro e
      by_cases ab : a = b
      · obtain ⟨i,hi,one,rest⟩ := ih.1 (by omega)
        refine ⟨i+1,by simpa using hi,by simpa using one,fun j ne => ?_⟩
        cases j with
        | zero => simp [ab]
        | succ j => simpa using rest j (by omega)
      · have : x = y := (dist_zero h).1 (by omega)
        subst this
        refine ⟨0,by simp,by simp; omega,fun j ne => ?_⟩
        cases j with
        | zero => exact absurd rfl ne
        | succ j => simp
    · rintro ⟨i,hi,one,rest⟩
      cases i with
      | zero =>
        have : x = y := by
          apply List.ext_getElem h
          intro j hj hk
          have := rest (j+1) (by omega)
          simpa [List.getD_eq_getElem?_getD,hj,hk] using this.symm
        have := (dist_zero h).2 this
        simp at one
        omega
      | succ i =>
        have ab := rest 0 (by omega)
        have := ih.2 ⟨i,by simpa using hi,by simpa using one,fun j ne => by
          simpa using rest (j+1) (by omega)⟩
        simp at ab
        omega
  | [], b :: y, h => by simp at h
  | a :: x, [], h => by simp at h

section
variable {n k : Nat} {bad : List (Nat × Nat × Nat × Nat)} {off : List (Nat × Nat)}

theorem pose_slide {x y : List Nat} (hx : x.length = n) (hy : y.length = n) :
    dist x y = 1 ↔ ∃ i, Slide i (pose n x) (pose n y) := by
  rw [dist_one (hx.trans hy.symm)]
  constructor
  · rintro ⟨i,hi,one,rest⟩
    exact ⟨⟨i,by omega⟩,one,fun j ne => rest j.val fun e => ne (Fin.ext e)⟩
  · rintro ⟨i,s⟩
    refine ⟨i.val,by omega,s.one,fun j ne => ?_⟩
    by_cases h : j < n
    · exact s.rest ⟨j,h⟩ fun e => ne (congrArg Fin.val e)
    · rw [getD_big (by omega),getD_big (by omega)]

theorem legalB_iff (wf : ∀ c, c ∈ bad → c.1 < n ∧ c.2.2.1 < n ∧ c.1 ≠ c.2.2.1) {x : List Nat}
    (mx : x ∈ words k n) : legalB bad x = true ↔ (ruled n k bad).Legal (pose n x) := by
  have mx := (mem_words.1 mx).2
  rw [legalB,List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i j _ => ⟨fun m => ?_,fun m => ?_⟩⟩
    · have := mx i.val i.isLt; show x.getD i.val 0 ≤ k-1; omega
    · have := h _ m; simp [pose] at this
    · have := h _ m; simp [pose] at this
  · intro h c m
    obtain ⟨i,a,j,b⟩ := c
    have w := wf _ m
    by_cases e : x.getD i 0 = a ∧ x.getD j 0 = b
    · have := (h.fit ⟨i,w.1⟩ ⟨j,w.2.1⟩ (fun e => w.2.2 (congrArg Fin.val e))).1
      refine absurd ?_ this
      show (i,x.getD i 0,j,x.getD j 0) ∈ bad
      rw [e.1,e.2]; exact m
    · have : ¬ (x.getD i 0 == a && x.getD j 0 == b) = true := by
        rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq]; exact e
      simpa only [Bool.not_eq_true',Bool.not_eq_true] using this

theorem boxB_iff (wf : ∀ c, c ∈ off → c.1 < n) {x : List Nat} :
    boxB off x = true ↔ InBox (without n off) (pose n x) := by
  rw [boxB,List.all_eq_true]
  constructor
  · intro h i m
    have := h _ m; simp [pose] at this
  · intro h c m
    obtain ⟨i,a⟩ := c
    have w := wf _ m
    by_cases e : x.getD i 0 = a
    · refine absurd ?_ (h ⟨i,w⟩)
      show (i,x.getD i 0) ∈ off
      rw [e]; exact m
    · simpa using e

theorem word_of (p : Fin n → Nat) (pos : 0 < k) (low : ∀ i, p i ≤ k-1) :
    ∃ x, x ∈ words k n ∧ p = pose n x := by
  refine ⟨(List.range n).map (fun i => if h : i < n then p ⟨i,h⟩ else 0),mem_words.2 ⟨by simp,?_⟩,?_⟩
  · intro i hi
    have := low ⟨i,hi⟩
    simp [List.getD_eq_getElem?_getD,hi]
    omega
  · funext i
    simp [pose,List.getD_eq_getElem?_getD,i.isLt]

theorem grows_steps (wf : ∀ c, c ∈ bad → c.1 < n ∧ c.2.2.1 < n ∧ c.1 ≠ c.2.2.1) {o : Fin n → Nat} :
    ∀ (track old : List (List Nat)),
    (∀ x, x ∈ old → x ∈ words k n ∧ (ruled n k bad).Legal (pose n x) ∧
      Steps (ruled n k bad) o (pose n x)) →
    grows bad (words k n) old track = true →
    ∀ x, x ∈ old ∨ x ∈ track → x ∈ words k n ∧ (ruled n k bad).Legal (pose n x) ∧
      Steps (ruled n k bad) o (pose n x)
  | [], old, h, _, x, m => h x (m.resolve_right (List.not_mem_nil x))
  | y :: t, old, h, g, x, m => by
    simp only [grows,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,contains_mem] at g
    obtain ⟨⟨⟨my,ly⟩,z,mz,dz⟩,g⟩ := g
    have hz := h z mz
    have ly := (legalB_iff wf my).1 ly
    obtain ⟨i,s⟩ := (pose_slide (mem_words.1 hz.1).1 (mem_words.1 my).1).1 dz
    refine grows_steps wf t (y :: old) ?_ g x ?_
    · intro w mw
      cases List.mem_cons.1 mw with
      | inl e => rw [e]; exact ⟨my,ly,steps_trans hz.2.2 (.slide hz.2.1 ly s (.stop _))⟩
      | inr mw => exact h w mw
    · cases m with
      | inl m => exact .inl (List.mem_cons_of_mem _ m)
      | inr m => cases List.mem_cons.1 m with
        | inl e => exact .inl (by rw [e]; exact List.mem_cons_self _ _)
        | inr m => exact .inr m

theorem name_inside {same : List (List Nat × List Nat)}
    (pos : 0 < k)
    (keep : ∀ x y, x ∈ words k n → y ∈ words k n → (ruled n k bad).Legal (pose n x) →
      (ruled n k bad).Legal (pose n y) → InBox (without n off) (pose n x) →
      InBox (without n off) (pose n y) → dist x y = 1 → name same x = name same y)
    {p q : Fin n → Nat} (h : Inside (ruled n k bad) (without n off) p q) :
    ∀ x y, x ∈ words k n → y ∈ words k n → p = pose n x → q = pose n y →
      name same x = name same y := by
  induction h with
  | stop p =>
    intro x y mx my ex ey
    have hx := (mem_words.1 mx).1
    have hy := (mem_words.1 my).1
    have : x = y := by
      apply List.ext_getElem (hx.trans hy.symm)
      intro j hj hk
      have := congrFun (ex.symm.trans ey) ⟨j,by omega⟩
      simpa [pose,List.getD_eq_getElem?_getD,hj,hk] using this
    rw [this]
  | @slide p q r i lp lq bp bq s _ ih =>
    intro x y mx my ex ey
    obtain ⟨z,mz,ez⟩ := word_of q pos lq.low
    subst ex
    subst ez
    exact (keep x z mx mz lp lq bp bq ((pose_slide (mem_words.1 mx).1 (mem_words.1 mz).1).2 ⟨i,s⟩)).trans
      (ih z y mz my rfl ey)

/-- A passed check shows many pieces. -/
theorem check_reach {o : List Nat} {track marks : List (List Nat)}
    {same : List (List Nat × List Nat)} (pos : 0 < k)
    (h : check n k bad off o track marks same = true) : Reach k n marks.length := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true,
    contains_mem,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.mem_filter,
    beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨wf,mo⟩,lo⟩,gr⟩,mk⟩,nd⟩,⟨c,mc,hc⟩⟩,wo⟩,keep⟩ := h
  have lo := (legalB_iff wf mo).1 lo
  have reach := grows_steps (o := pose n o) wf track [o]
    (fun x m => by rw [List.mem_singleton.1 m]; exact ⟨mo,lo,.stop _⟩) gr
  have good : ∀ x, x ∈ marks → x ∈ words k n ∧
      Cut (ruled n k bad) (without n off) (pose n o) (pose n x) := by
    intro x m
    have a := mk x m
    have b := reach x (by simpa using a.1)
    exact ⟨b.1,b.2.1,b.2.2,(boxB_iff wo).1 a.2⟩
  refine ⟨ruled n k bad,without n off,pose n o,marks.map (pose n),
    fun _ => by show k-1+1 = k; omega,⟨⟨c.1,hc.1⟩,c.2,by show c.2 ≤ k-1; omega,fun no => no mc⟩,
    ?_,?_,List.length_map _ _⟩
  · intro p m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.1 m
    exact (good x mx).2
  · have apart : marks.Pairwise (fun x y =>
        ¬ Inside (ruled n k bad) (without n off) (pose n x) (pose n y)) := by
      refine (List.pairwise_map.1 nd).imp_of_mem ?_
      intro x y mx my ne w
      refine ne (name_inside pos ?_ w x y (good x mx).1 (good y my).1 rfl rfl)
      intro x y mx my lx ly bx by' d
      cases keep x ⟨mx,(legalB_iff wf mx).2 lx,(boxB_iff wo).2 bx⟩ y
        ⟨my,(legalB_iff wf my).2 ly,(boxB_iff wo).2 by'⟩ with
      | inl h => exact absurd d h
      | inr h => exact h
    exact List.pairwise_map.2 apart

end

/-! ## Four places: more than two pieces per bar -/

set_option maxRecDepth 100000

theorem two_bars_check : check 2 4
  [(0,0,1,1), (0,2,1,1), (0,2,1,3), (0,3,1,0)]
  [(0,1), (1,2)] [0,0]
  [[1,0], [2,0], [1,1], [1,2], [0,2], [2,2], [0,3], [3,2], [3,1], [3,3]]
  [[0,0], [0,3], [2,0], [3,1], [3,3]]
  [] = true := by
  decide

theorem three_bars_check : check 3 4
  [(0,0,1,1), (0,1,1,3), (0,2,1,1), (0,3,1,0), (0,2,2,2), (0,3,2,3), (1,0,2,2), (1,2,2,0),
    (1,2,2,2), (1,3,2,3)]
  [(0,1), (2,1)] [0,0,0]
  [[1,0,0], [2,0,0], [1,1,0], [1,1,1], [1,2,1], [1,1,2], [0,2,1], [2,2,1], [1,1,3], [0,3,1],
    [3,2,1], [2,3,1], [1,0,3], [1,2,3], [0,3,0], [0,3,2], [3,1,1], [3,3,1], [2,3,0], [0,0,3],
    [2,0,3], [0,2,3], [2,2,3], [3,1,0], [3,1,2], [3,3,2]]
  [[0,0,0], [0,0,3], [0,2,3], [0,3,0], [0,3,2], [2,0,0], [2,0,3], [2,2,3], [2,3,0], [3,1,0],
    [3,1,2], [3,3,2]]
  [([3,3,0],[2,3,0])] = true := by
  decide

theorem four_bars_check : check 4 4
  [(0,0,1,1), (0,1,1,3), (0,2,1,1), (0,3,1,0), (0,1,2,2), (0,3,2,3), (0,0,3,1), (0,2,3,1),
    (0,3,3,0), (1,2,2,0), (1,2,2,2), (1,3,2,3), (1,1,3,0), (1,1,3,2), (1,3,3,2), (2,2,3,2),
    (2,3,3,3)]
  [(0,1), (2,1)] [3,2,1,2]
  [[2,2,1,2], [3,2,1,1], [3,2,1,3], [1,2,1,2], [3,1,1,1], [3,3,1,1], [3,1,1,3], [3,3,1,3],
    [0,2,1,2], [1,2,1,1], [1,2,1,3], [3,1,0,1], [3,1,2,1], [3,3,0,1], [3,3,2,1], [3,1,0,3],
    [3,1,2,3], [3,3,0,3], [3,3,2,3], [0,2,1,3], [1,1,1,1], [1,2,1,0], [1,1,1,3], [0,3,1,3],
    [1,0,1,1], [0,2,1,0], [2,2,1,0], [1,0,1,3], [0,3,0,3], [0,3,2,3], [1,0,0,1], [1,0,1,0],
    [0,3,1,0], [2,3,1,0], [0,0,1,3], [2,0,1,3], [1,0,0,0], [0,0,1,0], [2,0,1,0], [0,3,0,0],
    [0,3,2,0], [2,3,0,0], [2,3,2,0], [0,0,0,3], [0,0,2,3], [2,0,0,3], [2,0,2,3], [0,0,0,0],
    [2,0,0,0], [0,0,2,0], [2,0,2,0], [0,0,3,0], [1,0,3,0], [1,0,3,1], [1,1,3,1], [1,0,3,2],
    [1,2,3,1], [0,0,3,2], [2,0,3,2], [1,2,3,0], [1,2,3,2], [0,2,3,0], [2,2,3,0], [0,2,3,2],
    [2,2,3,2]]
  [[0,0,0,0], [0,0,0,3], [0,0,2,0], [0,0,2,3], [0,0,3,2], [0,2,3,0], [0,2,3,2], [0,3,0,0],
    [0,3,0,3], [0,3,2,0], [0,3,2,3], [2,0,0,0], [2,0,0,3], [2,0,2,0], [2,0,2,3], [2,0,3,2],
    [2,2,3,0], [2,2,3,2], [2,3,0,0], [3,3,0,3], [2,3,2,0], [3,3,2,3], [3,1,0,1], [3,1,0,3],
    [3,1,2,1], [3,1,2,3], [3,3,0,1], [3,3,2,1]]
  [([0,0,0,2],[0,0,0,3]), ([0,0,3,0],[0,0,2,0]), ([2,0,0,2],[2,0,0,3]), ([2,0,3,0],[2,0,2,0]),
    ([2,3,0,3],[3,3,0,3]), ([2,3,2,3],[3,3,2,3])] = true := by
  decide

/-- Two bars with four places and four forbidden pairs: five pieces. -/
theorem reach_five : Reach 4 2 5 := check_reach (by omega) two_bars_check

/-- Three bars with four places and ten forbidden pairs: twelve pieces. -/
theorem reach_twelve : Reach 4 3 12 := check_reach (by omega) three_bars_check

/-- Four bars with four places and seventeen forbidden pairs: 28 pieces. -/
theorem reach_twenty_eight : Reach 4 4 28 := check_reach (by omega) four_bars_check

/-! ## Results -/

section
variable {n k : Nat} {M : Machine (Fin n)} {B : Fin n → Nat → Prop} {o : Fin n → Nat}

theorem bound_all (two : 2 ≤ k) : Bound (Fin n) k n ((k-1)^n) := by
  have := bound_pow (I := Fin n) (Nat.le_refl 1) two (bound_zero k) n
  rwa [Nat.zero_add,Nat.one_mul] at this

/-- **The bound of the note.** A region of a machine with `n` bars of at most `k` places, cut by any
box, falls into a definite number of pieces, and this number is at most `(k-1)^n`. -/
theorem box_pieces (two : 2 ≤ k) (low : ∀ i, M.top i < k) (B : Fin n → Nat → Prop)
    (o : Fin n → Nat) : ∃ c, Pieces M B o c ∧ c ≤ (k-1)^n := by
  have bd := use_bound (M := M) (B := B) (o := o) (bound_all two) low
  obtain ⟨c,_,h⟩ := pieces_grow bd ((k-1)^n) [] (by simp) (fun p m => absurd m (List.not_mem_nil p))
    List.Pairwise.nil
  exact ⟨c,h,pieces_le (bound_all two) low h⟩

/-- The same bound for a list: poses of one region in a box, no two of them joined inside the box,
are at most `(k-1)^n`. -/
theorem apart_bound (two : 2 ≤ k) (low : ∀ i, M.top i < k) (l : List (Fin n → Nat))
    (cut : ∀ p, p ∈ l → Cut M B o p) (apart : l.Pairwise (fun p q => ¬ Inside M B p q)) :
    l.length ≤ (k-1)^n := use_bound (bound_all two) low l cut apart

/-- **A better bound.** The last bar that is left gives only `⌈k/2⌉` pieces, since pieces on one
track have gaps between them. -/
theorem box_pieces_better {c : Nat} (two : 2 ≤ k) {M : Machine (Fin (n+1))}
    {B : Fin (n+1) → Nat → Prop} {o : Fin (n+1) → Nat} (low : ∀ i, M.top i < k)
    (h : Pieces M B o c) : c ≤ (k+1)/2 * (k-1)^n := by
  have b := bound_pow (I := Fin (n+1)) (by omega) two (bound_one k) n
  rw [Nat.add_comm 1 n] at b
  exact pieces_le b low h

/-- So with four or more places the number `(k-1)^n` is never reached. -/
theorem never_reached {c : Nat} (four : 4 ≤ k) {M : Machine (Fin (n+1))}
    {B : Fin (n+1) → Nat → Prop} {o : Fin (n+1) → Nat} (low : ∀ i, M.top i < k)
    (h : Pieces M B o c) : c < (k-1)^(n+1) := by
  refine Nat.lt_of_le_of_lt (box_pieces_better (by omega) low h) ?_
  rw [Nat.pow_succ,Nat.mul_comm ((k-1)^n)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_pow_of_pos n (by omega))

/-- **A box that limits only one bar** cuts a region into at most `⌊2k/3⌋ (k-1)^n` pieces, where
`n` is the number of the other bars. -/
theorem one_bar_limited {c : Nat} (two : 2 ≤ k) {M : Machine (Fin (n+1))}
    {B : Fin (n+1) → Nat → Prop} {o : Fin (n+1) → Nat} (low : ∀ i, M.top i < k)
    (i : Fin (n+1)) (only : ∀ j a, j ≠ i → a ≤ M.top j → B j a) (h : Pieces M B o c) :
    c ≤ 2*k/3 * (k-1)^n := by
  obtain ⟨l,rfl,cut,apart,_⟩ := h
  obtain ⟨F,nd,len,all⟩ := all_bars (n+1)
  have b : Bound (Fin (n+1)) k n ((k-1)^n) := by
    have := bound_pow (I := Fin (n+1)) (Nat.le_refl 1) two (bound_zero k) n
    rwa [Nat.zero_add,Nat.one_mul] at this
  refine one_limited (Nat.pos_pow_of_pos n (by omega)) two b nd len (fun i _ => low i)
    (o := o) ⟨?_,?_,?_⟩ (all i) (fun j a _ ne la => only j a ne la)
  · exact fun p m => steps_walk all (cut p m).region (cut p m).legal
  · exact fun p m => (good_iff all).2 ⟨(cut p m).legal,(cut p m).box⟩
  · exact apart.imp fun no w => no (walk_inside all w)

/-- **Two places.** A box never cuts a region: two of its poses in the box are joined inside. -/
theorem two_places (low : ∀ i, M.top i ≤ 1) {p q : Fin n → Nat} (hp : Cut M B o p)
    (hq : Cut M B o q) : Inside M B p q := by
  apply Classical.byContradiction
  intro no
  have low' : ∀ i, M.top i < 2 := fun i => Nat.lt_succ_of_le (low i)
  have := apart_bound (k := 2) (Nat.le_refl 2) low' [p,q]
    (fun r m => by
      cases List.mem_cons.1 m with
      | inl e => rw [e]; exact hp
      | inr m => rw [List.mem_singleton.1 m]; exact hq)
    (List.pairwise_cons.2 ⟨fun r m => by rw [List.mem_singleton.1 m]; exact no,
      List.pairwise_singleton _ _⟩)
  rw [show 2-1 = 1 from rfl,Nat.one_pow] at this
  exact absurd this (by simp)

/-- **Three places.** The free machine with every bar kept off its middle place falls into exactly
`2^n` pieces. -/
theorem three_places (n : Nat) :
    Pieces (free n 2) (fun _ a => a ≠ 1) (fun _ => 0) (2^n) := by
  obtain ⟨l,len,cut,apart,full⟩ := free_pieces n 2
  have same : ∀ {p : Fin n → Nat}, (free n 2).Legal p →
      (InBox (evens n) p ↔ InBox (fun (_ : Fin n) a => a ≠ 1) p) := by
    intro p lp
    refine ⟨fun h i => ?_,fun h i => ?_⟩
    · have : p i % 2 = 0 := h i
      show p i ≠ 1
      omega
    · have a : p i ≤ 2 := lp.low i
      have b : p i ≠ 1 := h i
      show p i % 2 = 0
      omega
  have to : ∀ {p q}, Inside (free n 2) (fun _ a => a ≠ 1) p q → Inside (free n 2) (evens n) p q := by
    intro p q h
    induction h with
    | stop => exact .stop _
    | slide lp lq bp bq s _ ih => exact .slide lp lq ((same lp).2 bp) ((same lq).2 bq) s ih
  refine ⟨l,len,fun p m => ⟨(cut p m).legal,(cut p m).region,(same (cut p m).legal).1 (cut p m).box⟩,
    apart.imp fun no h => no (to h),?_⟩
  intro q cq
  obtain ⟨p,mp,h⟩ := full q ⟨cq.legal,cq.region,(same cq.legal).2 cq.box⟩
  rw [evens_stuck h]  at mp
  exact ⟨q,mp,.stop q⟩

/-- `c` is the largest number of pieces for `n` bars with `k` places: no region and box of a machine
with at most `k` places per bar give more, and some machine with exactly `k` places per bar and some
box that excludes a place give `c`. -/
def Largest (k n c : Nat) : Prop :=
  (∀ (M : Machine (Fin n)) (B : Fin n → Nat → Prop) (o : Fin n → Nat) (d : Nat),
    (∀ i, M.top i < k) → Pieces M B o d → d ≤ c) ∧
  ∃ (M : Machine (Fin n)) (B : Fin n → Nat → Prop) (o : Fin n → Nat),
    (∀ i, M.top i + 1 = k) ∧ Limits M B ∧ Pieces M B o c

/-- `Reach` speaks of pieces. -/
theorem reach_pieces {c : Nat} (two : 2 ≤ k) (h : Reach k n c) :
    ∃ (M : Machine (Fin n)) (B : Fin n → Nat → Prop) (o : Fin n → Nat) (d : Nat),
      (∀ i, M.top i + 1 = k) ∧ Limits M B ∧ Pieces M B o d ∧ c ≤ d := by
  obtain ⟨M,B,o,l,top,lim,cut,apart,rfl⟩ := h
  obtain ⟨d,hd,_⟩ := box_pieces (M := M) two (fun i => by have := top i; omega) B o
  exact ⟨M,B,o,d,top,lim,hd,apart_le_pieces hd l cut apart⟩

theorem largest_of {c : Nat} (two : 2 ≤ k) (b : Bound (Fin n) k n c) (h : Reach k n c) :
    Largest k n c := by
  refine ⟨fun M B o d low p => pieces_le b low p,?_⟩
  obtain ⟨M,B,o,d,top,lim,hd,le⟩ := reach_pieces two h
  have := pieces_le b (fun i => by have := top i; omega) hd
  have e : d = c := by omega
  exact ⟨M,B,o,top,lim,e ▸ hd⟩

/-- The free machine shows `⌈k/2⌉^n` pieces for every number of bars and places. -/
theorem reach_free (two : 2 ≤ k) : Reach k (n+1) (((k+1)/2)^(n+1)) := by
  obtain ⟨l,len,cut,apart,_⟩ := free_pieces (n+1) (k-1)
  refine ⟨free (n+1) (k-1),evens (n+1),fun _ => 0,l,fun _ => by show k-1+1 = k; omega,
    ⟨⟨0,by omega⟩,1,by show 1 ≤ k-1; omega,fun h => absurd h (by simp [evens])⟩,cut,apart,?_⟩
  rw [len,show (k-1)/2+1 = (k+1)/2 by omega]

/-- With two places the largest number is 1. -/
theorem largest_two (n : Nat) : Largest 2 (n+1) 1 := by
  refine largest_of (by omega) ?_ (by simpa using reach_free (k := 2) (n := n) (by omega))
  simpa using bound_all (n := n+1) (k := 2) (by omega)

/-- With three places the largest number is `2^n`. -/
theorem largest_three (n : Nat) : Largest 3 (n+1) (2^(n+1)) :=
  largest_of (by omega) (bound_all (by omega)) (reach_free (k := 3) (by omega))

/-- For one bar the largest number is `⌈k/2⌉`. -/
theorem largest_one_bar (two : 2 ≤ k) : Largest k 1 ((k+1)/2) :=
  largest_of two (bound_one k) (by simpa using reach_free (k := k) (n := 0) two)

/-- For two bars with four places it is 5, between `⌈k/2⌉^2 = 4` and `(k-1)^2 = 9`. -/
theorem largest_four_two : Largest 4 2 5 := largest_of (by omega) bound_five reach_five

/-- Four places per bar: at most `5 * 3^n` pieces for `n+2` bars. -/
theorem four_places_bound {c : Nat} {M : Machine (Fin (n+2))} {B : Fin (n+2) → Nat → Prop}
    {o : Fin (n+2) → Nat} (low : ∀ i, M.top i < 4) (h : Pieces M B o c) : c ≤ 5 * 3^n := by
  have b := bound_pow (I := Fin (n+2)) (by omega) (by omega) bound_five n
  rw [Nat.add_comm 2 n] at b
  exact pieces_le b low h

/-- Four places per bar: `4a` bars can give `28^a` pieces or more, for every `a ≥ 1`, while the free machine gives
only `16^a`. -/
theorem four_places_many (a : Nat) : Reach 4 (4*(a+1)) (28^(a+1)) := reach_pow reach_twenty_eight a

end

end BoxPieces
