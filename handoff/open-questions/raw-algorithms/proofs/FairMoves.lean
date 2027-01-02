-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# How many kinds of puzzles are there?

A puzzle is a collection of positions with moves and goals. Two puzzles can count as the same in
more than one way, and the number of kinds depends on that choice.

* `SameFair`: every move on one side is answered by one move on the other side.
* `SameStretched`: a move may be answered by any number of moves, also by none. Only solved or not
  solved is compared.

What is proved here, for puzzles that stay solved once they are solved (`Stays`):

* `kind_decides`: up to stretching a puzzle is one number, its kind. Solved is 0. Otherwise the kind
  is one more than the least number that no reachable position has. `every_kind` and `kinds_differ`
  say that all numbers occur and are different, so the list is infinite.
* `reversible_one`: if all moves can be undone, all solvable unsolved puzzles are one kind.
  `kind_two` gives the exact border: kind 2 means that nothing can go wrong, undoable or not.
* `two_raw_parts`: every finite solvable puzzle is, up to stretching, put together from walks (one
  move, solved) and traps (one move, solved or lost) by three ways of joining: solve both, solve
  either, solve one and then the other. `only_walks` and `only_traps`: neither part can be left out.
* `rows_of_four`: with "solve both" alone, the kinds 2, 3, 4 and 6 give every kind from 2 on.
  `both_rows` has the exact rule, and `either_is_both_shifted` says that "solve either" is
  "solve both" one kind up.
* `no_finite_list`: with fair moves no finite list of parts gives every puzzle by the same three ways
  of joining, not even every puzzle whose moves before the last one can all be undone.
* `two_ways_not_same`: two puzzles can imitate each other move by move and still differ in kind.

What was known. The numbers 0, 1, 2, ... with the moves of `ladder` are the Rieger-Nishimura ladder
of intuitionistic logic (Rieger 1949, Nishimura 1960), and that every finite model with one
variable maps onto a piece of it is classical, see Bezhanishvili and de Jongh, Intuitionistic logic,
https://eprints.illc.uva.nl/id/document/492, Definition 88 and Theorem 90. The joining theorems were
not found in a targeted search. That is not a proof that no earlier source exists.

What is not covered. Stretching forgets lengths, loops and names of moves. Positions are not parts.
-/

namespace FairMoves

structure Puzzle where
  Pos : Type
  move : Pos → Pos → Prop
  goal : Pos → Prop

/-- `Reach P p q`: some number of moves, maybe none, leads from `p` to `q`. -/
inductive Reach (P : Puzzle) : P.Pos → P.Pos → Prop
  | stay (p) : Reach P p p
  | step {p q r} : P.move p q → Reach P q r → Reach P p r

namespace Reach
variable {P : Puzzle}

theorem one {p q : P.Pos} (h : P.move p q) : Reach P p q := .step h (.stay q)

theorem trans {p q r : P.Pos} (h : Reach P p q) (k : Reach P q r) : Reach P p r := by
  induction h with
  | stay => exact k
  | step m _ ih => exact .step m (ih k)

end Reach

/-- Solved puzzles stay solved. -/
def Stays (P : Puzzle) : Prop := ∀ p q, P.goal p → P.move p q → P.goal q

theorem Stays.reach {P : Puzzle} (s : Stays P) {p q : P.Pos} (h : Reach P p q) :
    P.goal p → P.goal q := by
  induction h with
  | stay => exact id
  | step m _ ih => exact fun g => ih (s _ _ g m)

/-! ### Two ways to be the same -/

/-- A matching of positions in which one move answers one move. -/
def Fair (P Q : Puzzle) (R : P.Pos → Q.Pos → Prop) : Prop := ∀ p q, R p q →
  (P.goal p ↔ Q.goal q) ∧
  (∀ p', P.move p p' → ∃ q', Q.move q q' ∧ R p' q') ∧
  (∀ q', Q.move q q' → ∃ p', P.move p p' ∧ R p' q')

/-- A matching of positions in which any number of moves answers one move. -/
def Stretched (P Q : Puzzle) (R : P.Pos → Q.Pos → Prop) : Prop := ∀ p q, R p q →
  (P.goal p ↔ Q.goal q) ∧
  (∀ p', P.move p p' → ∃ q', Reach Q q q' ∧ R p' q') ∧
  (∀ q', Q.move q q' → ∃ p', Reach P p p' ∧ R p' q')

def SameFair (P : Puzzle) (p : P.Pos) (Q : Puzzle) (q : Q.Pos) : Prop := ∃ R, Fair P Q R ∧ R p q

def SameStretched (P : Puzzle) (p : P.Pos) (Q : Puzzle) (q : Q.Pos) : Prop :=
  ∃ R, Stretched P Q R ∧ R p q

theorem SameFair.symm {P Q : Puzzle} {p q} (h : SameFair P p Q q) : SameFair Q q P p := by
  obtain ⟨R, b, r⟩ := h
  exact ⟨fun y x => R x y, fun y x h => ⟨(b x y h).1.symm, (b x y h).2.2, (b x y h).2.1⟩, r⟩

theorem SameFair.trans {P Q S : Puzzle} {p q s} (h : SameFair P p Q q) (k : SameFair Q q S s) :
    SameFair P p S s := by
  obtain ⟨R, b, r⟩ := h
  obtain ⟨T, c, t⟩ := k
  refine ⟨fun x z => ∃ y, R x y ∧ T y z, ?_, q, r, t⟩
  rintro x z ⟨y, r, t⟩
  obtain ⟨g1, f1, b1⟩ := b x y r
  obtain ⟨g2, f2, b2⟩ := c y z t
  refine ⟨g1.trans g2, fun x' m => ?_, fun z' m => ?_⟩
  · obtain ⟨y', m', r'⟩ := f1 x' m
    obtain ⟨z', m'', t'⟩ := f2 y' m'
    exact ⟨z', m'', y', r', t'⟩
  · obtain ⟨y', m', t'⟩ := b2 z' m
    obtain ⟨x', m'', r'⟩ := b1 y' m'
    exact ⟨x', m'', y', r', t'⟩

/-- A fair matching is a stretched one. -/
theorem SameFair.stretched {P Q : Puzzle} {p q} (h : SameFair P p Q q) : SameStretched P p Q q := by
  obtain ⟨R, b, r⟩ := h
  refine ⟨R, fun x y h => ⟨(b x y h).1, fun x' m => ?_, fun y' m => ?_⟩, r⟩
  · obtain ⟨y', m', r'⟩ := (b x y h).2.1 x' m
    exact ⟨y', .one m', r'⟩
  · obtain ⟨x', m', r'⟩ := (b x y h).2.2 y' m
    exact ⟨x', .one m', r'⟩

section walks
variable {P Q : Puzzle} {R : P.Pos → Q.Pos → Prop}

theorem Stretched.forth (b : Stretched P Q R) {p p' : P.Pos} (h : Reach P p p') :
    ∀ q, R p q → ∃ q', Reach Q q q' ∧ R p' q' := by
  induction h with
  | stay => exact fun q r => ⟨q, .stay q, r⟩
  | step m _ ih =>
    intro q r
    obtain ⟨q₁, h₁, r₁⟩ := (b _ _ r).2.1 _ m
    obtain ⟨q₂, h₂, r₂⟩ := ih q₁ r₁
    exact ⟨q₂, h₁.trans h₂, r₂⟩

theorem Stretched.back (b : Stretched P Q R) {q q' : Q.Pos} (h : Reach Q q q') :
    ∀ p, R p q → ∃ p', Reach P p p' ∧ R p' q' := by
  induction h with
  | stay => exact fun p r => ⟨p, .stay p, r⟩
  | step m _ ih =>
    intro p r
    obtain ⟨p₁, h₁, r₁⟩ := (b _ _ r).2.2 _ m
    obtain ⟨p₂, h₂, r₂⟩ := ih p₁ r₁
    exact ⟨p₂, h₁.trans h₂, r₂⟩

end walks

theorem SameStretched.symm {P Q : Puzzle} {p q} (h : SameStretched P p Q q) :
    SameStretched Q q P p := by
  obtain ⟨R, b, r⟩ := h
  exact ⟨fun y x => R x y, fun y x h => ⟨(b x y h).1.symm, (b x y h).2.2, (b x y h).2.1⟩, r⟩

theorem SameStretched.trans {P Q S : Puzzle} {p q s} (h : SameStretched P p Q q)
    (k : SameStretched Q q S s) : SameStretched P p S s := by
  obtain ⟨R, b, r⟩ := h
  obtain ⟨T, c, t⟩ := k
  refine ⟨fun x z => ∃ y, R x y ∧ T y z, ?_, q, r, t⟩
  rintro x z ⟨y, r, t⟩
  refine ⟨(b x y r).1.trans (c y z t).1, fun x' m => ?_, fun z' m => ?_⟩
  · obtain ⟨y', m', r'⟩ := (b x y r).2.1 x' m
    obtain ⟨z', m'', t'⟩ := c.forth m' z t
    exact ⟨z', m'', y', r', t'⟩
  · obtain ⟨y', m', t'⟩ := (c y z t).2.2 z' m
    obtain ⟨x', m'', r'⟩ := b.back m' x r
    exact ⟨x', m'', y', r', t'⟩

/-! ### The kind of a position -/

/-- Kind 0 is solved. Kind `n+1` is unsolved, reaches every kind below `n`, and does not reach
kind `n`. -/
def Kind (P : Puzzle) : Nat → P.Pos → Prop
  | 0, p => P.goal p
  | n + 1, p => ¬ P.goal p ∧ (∀ m, (h : m < n) → ∃ q, Reach P p q ∧ Kind P m q) ∧
      ¬ ∃ q, Reach P p q ∧ Kind P n q
termination_by n => n

section kind
variable {P Q : Puzzle}

theorem kind_zero (p : P.Pos) : Kind P 0 p ↔ P.goal p := by rw [Kind]

theorem kind_succ (n : Nat) (p : P.Pos) : Kind P (n + 1) p ↔ ¬ P.goal p ∧
    (∀ m, m < n → ∃ q, Reach P p q ∧ Kind P m q) ∧ ¬ ∃ q, Reach P p q ∧ Kind P n q := by
  rw [Kind]

/-- A position has at most one kind. -/
theorem kind_unique {m n : Nat} {p : P.Pos} (h : Kind P m p) (k : Kind P n p) : m = n := by
  have key : ∀ {a b : Nat}, Kind P a p → Kind P b p → ¬ a < b := by
    intro a b h k l
    cases b with
    | zero => omega
    | succ b =>
      rw [kind_succ] at k
      cases a with
      | zero => exact k.1 ((kind_zero p).1 h)
      | succ a =>
        rw [kind_succ] at h
        exact h.2.2 (k.2.1 a (by omega))
  have := key h k
  have := key k h
  omega

/-- A position without a kind reaches every kind. That needs infinitely many positions. -/
theorem kind_or_all (p : P.Pos) : (∃ n, Kind P n p) ∨ ∀ n, ∃ q, Reach P p q ∧ Kind P n q := by
  by_cases none : ∃ n, Kind P n p
  · exact .inl none
  · refine .inr fun n => ?_
    induction n using Nat.strongRecOn with
    | _ n ih =>
      refine Classical.byContradiction fun no => none ⟨n + 1, ?_⟩
      rw [kind_succ]
      exact ⟨fun g => none ⟨0, (kind_zero p).2 g⟩, ih, no⟩

/-- What a position of kind `n` reaches: kind `n` and the kinds up to `n - 2`. -/
theorem kind_sees (s : Stays P) {m n : Nat} {p q : P.Pos} (h : Kind P n p) (r : Reach P p q)
    (k : Kind P m q) : m = n ∨ m + 2 ≤ n := by
  cases n with
  | zero => exact .inl (kind_unique k ((kind_zero q).2 (s.reach r ((kind_zero p).1 h))))
  | succ n =>
    rw [kind_succ] at h
    by_cases le : m ≤ n
    · by_cases eq : m = n
      · exact absurd ⟨q, r, eq ▸ k⟩ h.2.2
      · exact .inr (by omega)
    · cases m with
      | zero => omega
      | succ m =>
        rw [kind_succ] at k
        by_cases eq : m = n
        · exact .inl (by omega)
        · obtain ⟨x, rx, kx⟩ := k.2.1 n (by omega)
          exact absurd ⟨x, r.trans rx, kx⟩ h.2.2

theorem sees_below {m n : Nat} {p : P.Pos} (h : Kind P n p) (l : m + 2 ≤ n) :
    ∃ q, Reach P p q ∧ Kind P m q := by
  cases n with
  | zero => omega
  | succ n => exact ((kind_succ n p).1 h).2.1 m (by omega)

/-- Stretching keeps the kind. -/
theorem same_kind {p : P.Pos} {q : Q.Pos} (h : SameStretched P p Q q) (n : Nat) :
    Kind P n p ↔ Kind Q n q := by
  obtain ⟨R, b, r⟩ := h
  induction n using Nat.strongRecOn generalizing p q with
  | _ n ih =>
    cases n with
    | zero => rw [kind_zero, kind_zero]; exact (b p q r).1
    | succ n =>
      have sees : ∀ m, m < n + 1 →
          ((∃ x, Reach P p x ∧ Kind P m x) ↔ ∃ y, Reach Q q y ∧ Kind Q m y) := by
        intro m l
        constructor
        · rintro ⟨x, rx, kx⟩
          obtain ⟨y, ry, xy⟩ := b.forth rx q r
          exact ⟨y, ry, (ih m l xy).1 kx⟩
        · rintro ⟨y, ry, ky⟩
          obtain ⟨x, rx, xy⟩ := b.back ry p r
          exact ⟨x, rx, (ih m l xy).2 ky⟩
      rw [kind_succ, kind_succ]
      refine and_congr (not_congr (b p q r).1) (and_congr ?_ (not_congr (sees n (by omega))))
      exact forall_congr' fun m => forall_congr' fun l => sees m (by omega)

/-- **The kind decides.** Two puzzles that stay solved are the same up to stretching exactly when
their kinds agree. This includes infinite puzzles, where one more kind "none" can occur. -/
theorem kind_decides (sp : Stays P) (sq : Stays Q) (p : P.Pos) (q : Q.Pos) :
    SameStretched P p Q q ↔ ∀ n, Kind P n p ↔ Kind Q n q := by
  refine ⟨same_kind, fun h => ⟨fun x y => ∀ n, Kind P n x ↔ Kind Q n y, ?_, h⟩⟩
  have half : ∀ {A B : Puzzle}, Stays A → ∀ {x x' : A.Pos} {y : B.Pos},
      (∀ n, Kind A n x ↔ Kind B n y) → A.move x x' →
      ∃ y', Reach B y y' ∧ ∀ n, Kind A n x' ↔ Kind B n y' := by
    intro A B sa x x' y h m
    have fix : ∀ {k : Nat} {y' : B.Pos}, Kind A k x' → Kind B k y' →
        ∀ n, Kind A n x' ↔ Kind B n y' := fun kx ky n =>
      ⟨fun z => kind_unique z kx ▸ ky, fun z => kind_unique z ky ▸ kx⟩
    rcases kind_or_all x with ⟨n, kx⟩ | all
    · rcases kind_or_all x' with ⟨k, kx'⟩ | all'
      · rcases kind_sees sa kx (.one m) kx' with e | l
        · exact ⟨y, .stay y, fix kx' (e ▸ (h n).1 kx)⟩
        · obtain ⟨y', r, ky⟩ := sees_below ((h n).1 kx) l
          exact ⟨y', r, fix kx' ky⟩
      · obtain ⟨z, rz, kz⟩ := all' (n + 1)
        have := kind_sees sa kx ((Reach.one m).trans rz) kz
        omega
    · have free : ∀ n, ¬ Kind A n x := by
        intro n kx
        obtain ⟨z, rz, kz⟩ := all (n + 1)
        have := kind_sees sa kx rz kz
        omega
      have ally : ∀ n, ∃ z, Reach B y z ∧ Kind B n z := by
        rcases kind_or_all y with ⟨n, ky⟩ | ally
        · exact absurd ((h n).2 ky) (free n)
        · exact ally
      rcases kind_or_all x' with ⟨k, kx'⟩ | all'
      · obtain ⟨y', r, ky⟩ := ally k
        exact ⟨y', r, fix kx' ky⟩
      · refine ⟨y, .stay y, fun n => ⟨fun kx' => ?_, fun ky => absurd ((h n).2 ky) (free n)⟩⟩
        obtain ⟨z, rz, kz⟩ := all' (n + 1)
        have := kind_sees sa kx' rz kz
        omega
  intro x y h
  refine ⟨by rw [← kind_zero, ← kind_zero]; exact h 0, fun x' m => half sp h m, fun y' m => ?_⟩
  obtain ⟨x', r, k⟩ := half sq (fun n => (h n).symm) m
  exact ⟨x', r, fun n => (k n).symm⟩

theorem same_of_kind (sp : Stays P) (sq : Stays Q) {p : P.Pos} {q : Q.Pos} {n : Nat}
    (h : Kind P n p) (k : Kind Q n q) : SameStretched P p Q q :=
  (kind_decides sp sq p q).2 fun _ => ⟨fun z => kind_unique z h ▸ k, fun z => kind_unique z k ▸ h⟩

end kind

/-! ### The ladder: one puzzle for every kind -/

/-- Position `i` can move to `j` exactly when `j + 2 ≤ i`, and 0 is solved. -/
def ladder : Puzzle := ⟨Nat, fun i j => j + 2 ≤ i, fun i => i = 0⟩

theorem ladder_stays : Stays ladder := by
  intro (p : Nat) (q : Nat) (g : p = 0) (m : q + 2 ≤ p)
  exact absurd m (by omega)

theorem ladder_reach {i j : Nat} (h : Reach ladder i j) : j = i ∨ j + 2 ≤ i := by
  have key : ∀ {x y : ladder.Pos}, Reach ladder x y → ∀ i j : Nat, x = i → y = j →
      j = i ∨ j + 2 ≤ i := by
    intro x y h
    induction h with
    | stay => exact fun i j e f => .inl (f.symm.trans e)
    | step m _ ih =>
      rename_i a b c _
      intro i j e f
      have m' : @LE.le Nat _ (@HAdd.hAdd Nat Nat Nat _ b 2) i := e ▸ m
      rcases ih b j rfl f with h | h <;> exact .inr (by omega)
  exact key h i j rfl rfl

/-- **Every number is a kind.** -/
theorem every_kind (n : Nat) : Kind ladder n n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => exact (kind_zero (P := ladder) (0 : Nat)).2 rfl
    | succ n =>
      rw [kind_succ]
      refine ⟨fun g => absurd (show n + 1 = 0 from g) (by omega), fun m l => ?_, ?_⟩
      · exact ⟨m, .one (show m + 2 ≤ n + 1 by omega), ih m (by omega)⟩
      · rintro ⟨(q : Nat), r, k⟩
        have l := ladder_reach r
        by_cases e : q = n + 1
        · cases n with
          | zero => exact absurd (show q = 0 from (kind_zero (P := ladder) q).1 k) (by omega)
          | succ n =>
            exact ((kind_succ n _).1 k).2.2 ⟨n, .one (show n + 2 ≤ q by omega), ih n (by omega)⟩
        · have := kind_unique k (ih q (by omega))
          omega

/-- **Different numbers are different kinds**, so the list of kinds is infinite. -/
theorem kinds_differ {m n : Nat} (h : SameStretched ladder m ladder n) : m = n :=
  kind_unique ((same_kind h m).1 (every_kind m)) (every_kind n)

theorem same_ladder {P : Puzzle} (s : Stays P) {p : P.Pos} {n : Nat} (h : Kind P n p) :
    SameStretched P p ladder n := same_of_kind s ladder_stays h (every_kind n)

/-! ### Finite puzzles -/

/-- All positions are in some list. -/
def Finite (P : Puzzle) : Prop := ∃ l : List P.Pos, ∀ p, p ∈ l

/-- Different numbers need different entries of a list. -/
theorem count_le {α : Type} (T : Nat → α → Prop) (one : ∀ m n a, T m a → T n a → m = n)
    (l : List α) : ∀ (s : List Nat), s.Nodup → (∀ n ∈ s, ∃ a ∈ l, T n a) → s.length ≤ l.length := by
  induction l with
  | nil =>
    intro s _ h
    cases s with
    | nil => exact Nat.le_refl _
    | cons n s => obtain ⟨a, m, _⟩ := h n (List.mem_cons_self _ _); cases m
  | cons a l ih =>
    intro s nd h
    by_cases hit : ∃ n ∈ s, T n a
    · obtain ⟨n, ns, na⟩ := hit
      have := ih (s.erase n) (nd.erase n) fun m hm => by
        have hm' := (List.Nodup.mem_erase_iff nd).1 hm
        obtain ⟨b, bl, mb⟩ := h m hm'.2
        rcases List.mem_cons.1 bl with e | bl
        · exact absurd (one m n a (e ▸ mb) na) hm'.1
        · exact ⟨b, bl, mb⟩
      rw [List.length_erase_of_mem ns] at this
      rw [List.length_cons]
      omega
    · have := ih s nd fun m hm => by
        obtain ⟨b, bl, mb⟩ := h m hm
        rcases List.mem_cons.1 bl with e | bl
        · exact absurd ⟨m, hm, e ▸ mb⟩ hit
        · exact ⟨b, bl, mb⟩
      rw [List.length_cons]
      omega

/-- **A kind needs as many positions as its number**, from 2 on. The ladder shows that this is
enough, since position `n` of it reaches itself and `0, ..., n - 2`. -/
theorem kind_le_size {P : Puzzle} (l : List P.Pos) (all : ∀ p, p ∈ l) {n : Nat} {p : P.Pos}
    (h : Kind P n p) : n ≤ l.length := by
  cases n with
  | zero => omega
  | succ n =>
    have := count_le (Kind P) (fun _ _ _ => kind_unique) l ((n + 1) :: List.range n)
      (List.nodup_cons.2 ⟨fun m => by have := List.mem_range.1 m; omega, List.nodup_range n⟩)
      (fun m hm => by
        rcases List.mem_cons.1 hm with e | hm
        · exact ⟨p, all p, e ▸ h⟩
        · obtain ⟨q, _, k⟩ := ((kind_succ n p).1 h).2.1 m (List.mem_range.1 hm)
          exact ⟨q, all q, k⟩)
    rw [List.length_cons, List.length_range] at this
    exact this

/-- Every position of a finite puzzle has a kind. -/
theorem finite_kind {P : Puzzle} (f : Finite P) (p : P.Pos) : ∃ n, Kind P n p := by
  obtain ⟨l, all⟩ := f
  rcases kind_or_all p with h | h
  · exact h
  · obtain ⟨q, _, k⟩ := h (l.length + 1)
    have := kind_le_size l all k
    omega

/-! ### What the first kinds mean, and moves that can be undone -/

/-- Kind 1 is lost: no goal can be reached. -/
theorem kind_one {P : Puzzle} (p : P.Pos) : Kind P 1 p ↔ ¬ ∃ q, Reach P p q ∧ P.goal q := by
  rw [kind_succ]
  constructor
  · rintro ⟨_, _, h⟩ ⟨q, r, g⟩
    exact h ⟨q, r, (kind_zero q).2 g⟩
  · intro h
    refine ⟨fun g => h ⟨p, .stay p, g⟩, fun m l => absurd l (by omega), ?_⟩
    rintro ⟨q, r, k⟩
    exact h ⟨q, r, (kind_zero q).1 k⟩

/-- **The exact border.** Kind 2 is unsolved with the goal in reach whatever is played. -/
theorem kind_two {P : Puzzle} (p : P.Pos) : Kind P 2 p ↔
    ¬ P.goal p ∧ ∀ q, Reach P p q → ∃ g, Reach P q g ∧ P.goal g := by
  rw [kind_succ]
  constructor
  · rintro ⟨n, _, h⟩
    refine ⟨n, fun q r => Classical.byContradiction fun no => h ⟨q, r, (kind_one q).2 no⟩⟩
  · rintro ⟨n, h⟩
    refine ⟨n, fun m l => ?_, ?_⟩
    · obtain ⟨g, r, k⟩ := h p (.stay p)
      cases m with
      | zero => exact ⟨g, r, (kind_zero g).2 k⟩
      | succ m => omega
    · rintro ⟨q, r, k⟩
      exact (kind_one q).1 k (h q r)

def Undoable (P : Puzzle) : Prop := ∀ p q, P.move p q → P.move q p

theorem Undoable.reach {P : Puzzle} (u : Undoable P) {p q : P.Pos} (h : Reach P p q) :
    Reach P q p := by
  induction h with
  | stay => exact .stay _
  | step m _ ih => exact ih.trans (.one (u _ _ m))

/-- The same puzzle, but play stops at a goal. -/
def stopped (P : Puzzle) : Puzzle := ⟨P.Pos, fun p q => ¬ P.goal p ∧ P.move p q, P.goal⟩

theorem stopped_stays (P : Puzzle) : Stays (stopped P) := fun _ _ g m => absurd g m.1

/-- A walk to a goal can be stopped at the first goal. -/
theorem first_goal {P : Puzzle} {p q : P.Pos} (h : Reach P p q) (g : P.goal q) :
    ∃ r, Reach (stopped P) p r ∧ P.goal r := by
  induction h with
  | stay p => exact ⟨p, .stay (P := stopped P) p, g⟩
  | step m _ ih =>
    rename_i a b c _
    by_cases ga : P.goal a
    · exact ⟨a, .stay (P := stopped P) a, ga⟩
    · obtain ⟨r, h, gr⟩ := ih g
      exact ⟨r, .step (P := stopped P) ⟨ga, m⟩ h, gr⟩

theorem stopped_reach {P : Puzzle} {a b : (stopped P).Pos} (h : Reach (stopped P) a b) :
    Reach P a b := by
  induction h with
  | stay x => exact Reach.stay (P := P) x
  | step m _ ih => exact Reach.step (P := P) m.2 ih

/-- If every move can be undone and play stops at the goal, every solvable unsolved position has
kind 2. -/
theorem undoable_kind {P : Puzzle} (u : Undoable P) {p : P.Pos} (n : ¬ P.goal p)
    (s : ∃ q, Reach P p q ∧ P.goal q) : Kind (stopped P) 2 p := by
  obtain ⟨g, r, k⟩ := s
  refine (kind_two _).2 ⟨n, fun q h => ?_⟩
  exact first_goal ((u.reach (stopped_reach h)).trans r) k

/-- **One kind for everything that can be undone.** Here play may also go on after the goal. -/
theorem reversible_one {P Q : Puzzle} (up : Undoable P) (uq : Undoable Q) {p : P.Pos} {q : Q.Pos}
    (np : ¬ P.goal p) (nq : ¬ Q.goal q) (sp : ∃ g, Reach P p g ∧ P.goal g)
    (sq : ∃ g, Reach Q q g ∧ Q.goal g) : SameStretched P p Q q := by
  refine ⟨fun x y => Reach P p x ∧ Reach Q q y ∧ (P.goal x ↔ Q.goal y), ?_,
    .stay p, .stay q, iff_of_false np nq⟩
  rintro x y ⟨rx, ry, e⟩
  refine ⟨e, fun x' m => ?_, fun y' m => ?_⟩
  · by_cases g : P.goal x'
    · obtain ⟨z, rz, gz⟩ := sq
      exact ⟨z, (uq.reach ry).trans rz, rx.trans (.one m), rz, iff_of_true g gz⟩
    · exact ⟨q, uq.reach ry, rx.trans (.one m), .stay q, iff_of_false g nq⟩
  · by_cases g : Q.goal y'
    · obtain ⟨z, rz, gz⟩ := sp
      exact ⟨z, (up.reach rx).trans rz, rz, ry.trans (.one m), iff_of_true gz g⟩
    · exact ⟨p, up.reach rx, .stay p, ry.trans (.one m), iff_of_false np g⟩

/-! ### Joining puzzles -/

/-- Two puzzles side by side, both have to be solved. One of them moves at a time. -/
def both (P Q : Puzzle) : Puzzle where
  Pos := P.Pos × Q.Pos
  move x y := (P.move x.1 y.1 ∧ y.2 = x.2) ∨ (Q.move x.2 y.2 ∧ y.1 = x.1)
  goal x := P.goal x.1 ∧ Q.goal x.2

/-- Two puzzles side by side, play stops when one of them is solved. -/
def either (P Q : Puzzle) : Puzzle where
  Pos := P.Pos × Q.Pos
  move x y := ¬ (P.goal x.1 ∨ Q.goal x.2) ∧
    ((P.move x.1 y.1 ∧ y.2 = x.2) ∨ (Q.move x.2 y.2 ∧ y.1 = x.1))
  goal x := P.goal x.1 ∨ Q.goal x.2

/-- First one puzzle, then another. The solved positions of the first are the start of the second. -/
def andThen (P Q : Puzzle) (q : Q.Pos) : Puzzle where
  Pos := P.Pos ⊕ Q.Pos
  move
    | .inl x, .inl x' => ¬ P.goal x ∧ P.move x x'
    | .inl x, .inr y => P.goal x ∧ Q.move q y
    | .inr y, .inr y' => Q.move y y'
    | .inr _, .inl _ => False
  goal
    | .inl x => P.goal x ∧ Q.goal q
    | .inr y => Q.goal y

section joins
variable {P Q P' Q' : Puzzle}

theorem both_stays (sp : Stays P) (sq : Stays Q) : Stays (both P Q) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨g, h⟩ (⟨m, e⟩ | ⟨m, e⟩)
  · exact ⟨sp _ _ g m, by rw [show d = b from e]; exact h⟩
  · exact ⟨by rw [show c = a from e]; exact g, sq _ _ h m⟩

theorem either_stays : Stays (either P Q) := fun _ _ g m => absurd g m.1

theorem then_stays (sq : Stays Q) (q : Q.Pos) : Stays (andThen P Q q) := by
  rintro (a | a) (b | b) g m
  · exact absurd g.1 m.1
  · exact sq _ _ g.2 m.2
  · exact m.elim
  · exact sq _ _ g m

theorem both_left {a a' : P.Pos} (b : Q.Pos) (h : Reach P a a') : Reach (both P Q) (a, b) (a', b) := by
  induction h with
  | stay => exact .stay _
  | step m _ ih => exact Reach.step (P := both P Q) (q := (_, b)) (Or.inl ⟨m, rfl⟩) ih

theorem both_right (a : P.Pos) {b b' : Q.Pos} (h : Reach Q b b') :
    Reach (both P Q) (a, b) (a, b') := by
  induction h with
  | stay => exact .stay _
  | step m _ ih => exact Reach.step (P := both P Q) (q := (a, _)) (Or.inr ⟨m, rfl⟩) ih

/-- Joining with "both" respects sameness. -/
theorem both_same {p p' q q'} (h : SameStretched P p P' p') (k : SameStretched Q q Q' q') :
    SameStretched (both P Q) (p, q) (both P' Q') (p', q') := by
  obtain ⟨R, b, r⟩ := h
  obtain ⟨T, c, t⟩ := k
  refine ⟨fun x y => R x.1 y.1 ∧ T x.2 y.2, ?_, r, t⟩
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ ⟨r, t⟩
  refine ⟨and_congr (b _ _ r).1 (c _ _ t).1, ?_, ?_⟩
  · rintro ⟨z1, z2⟩ (⟨m, e⟩ | ⟨m, e⟩)
    · obtain ⟨w, rw', s⟩ := (b _ _ r).2.1 _ m
      exact ⟨(w, y2), both_left _ rw', s, by rw [show z2 = x2 from e]; exact t⟩
    · obtain ⟨w, rw', s⟩ := (c _ _ t).2.1 _ m
      exact ⟨(y1, w), both_right _ rw', by rw [show z1 = x1 from e]; exact r, s⟩
  · rintro ⟨z1, z2⟩ (⟨m, e⟩ | ⟨m, e⟩)
    · obtain ⟨w, rw', s⟩ := (b _ _ r).2.2 _ m
      exact ⟨(w, x2), both_left _ rw', s, by rw [show z2 = y2 from e]; exact t⟩
    · obtain ⟨w, rw', s⟩ := (c _ _ t).2.2 _ m
      exact ⟨(x1, w), both_right _ rw', by rw [show z1 = y1 from e]; exact r, s⟩

theorem either_left (sp : Stays P) {a a' : P.Pos} {b : Q.Pos} (nb : ¬ Q.goal b) (h : Reach P a a')
    (na : ¬ P.goal a') : Reach (either P Q) (a, b) (a', b) := by
  induction h with
  | stay => exact .stay _
  | step m r ih =>
    refine Reach.step (P := either P Q) (q := (_, b)) ⟨?_, Or.inl ⟨m, rfl⟩⟩ (ih na)
    rintro (g | g)
    · exact na (sp.reach r (sp _ _ g m))
    · exact nb g

theorem either_right (sq : Stays Q) {a : P.Pos} {b b' : Q.Pos} (na : ¬ P.goal a) (h : Reach Q b b')
    (nb : ¬ Q.goal b') : Reach (either P Q) (a, b) (a, b') := by
  induction h with
  | stay => exact .stay _
  | step m r ih =>
    refine Reach.step (P := either P Q) (q := (a, _)) ⟨?_, Or.inr ⟨m, rfl⟩⟩ (ih nb)
    rintro (g | g)
    · exact na g
    · exact nb (sq.reach r (sq _ _ g m))

theorem either_left_goal {a a' : P.Pos} (b : Q.Pos) (h : Reach P a a') (g : P.goal a') :
    ∃ x, Reach (either P Q) (a, b) x ∧ (either P Q).goal x := by
  induction h with
  | stay => exact ⟨_, .stay _, Or.inl g⟩
  | step m _ ih =>
    rename_i x y z _
    by_cases done : (either P Q).goal (x, b)
    · exact ⟨_, .stay _, done⟩
    · obtain ⟨w, r, gw⟩ := ih g
      exact ⟨w, Reach.step (P := either P Q) (q := (y, b)) ⟨done, Or.inl ⟨m, rfl⟩⟩ r, gw⟩

theorem either_right_goal (a : P.Pos) {b b' : Q.Pos} (h : Reach Q b b') (g : Q.goal b') :
    ∃ x, Reach (either P Q) (a, b) x ∧ (either P Q).goal x := by
  induction h with
  | stay => exact ⟨_, .stay _, Or.inr g⟩
  | step m _ ih =>
    rename_i x y z _
    by_cases done : (either P Q).goal (a, x)
    · exact ⟨_, .stay _, done⟩
    · obtain ⟨w, r, gw⟩ := ih g
      exact ⟨w, Reach.step (P := either P Q) (q := (a, y)) ⟨done, Or.inr ⟨m, rfl⟩⟩ r, gw⟩

/-- Joining with "either" respects sameness. -/
theorem either_same (sp : Stays P) (sq : Stays Q) (sp' : Stays P') (sq' : Stays Q') {p p' q q'}
    (h : SameStretched P p P' p') (k : SameStretched Q q Q' q') :
    SameStretched (either P Q) (p, q) (either P' Q') (p', q') := by
  have half : ∀ {A B A' B' : Puzzle} {R : A.Pos → A'.Pos → Prop} {T : B.Pos → B'.Pos → Prop},
      Stays A' → Stays B' → Stretched A A' R → Stretched B B' T → ∀ (x x' : A.Pos × B.Pos)
      (y : A'.Pos × B'.Pos), R x.1 y.1 → T x.2 y.2 → (either A B).move x x' →
      ∃ y', Reach (either A' B') y y' ∧ (((either A B).goal x' ∧ (either A' B').goal y') ∨
        (R x'.1 y'.1 ∧ T x'.2 y'.2)) := by
    rintro A B A' B' R T sa sb b c ⟨x1, x2⟩ ⟨z1, z2⟩ ⟨y1, y2⟩ r t ⟨n, h⟩
    have n1 : ¬ A'.goal y1 := fun g => n (.inl ((b _ _ r).1.2 g))
    have n2 : ¬ B'.goal y2 := fun g => n (.inr ((c _ _ t).1.2 g))
    rcases h with ⟨m, e⟩ | ⟨m, e⟩
    · obtain ⟨w, rw', s⟩ := (b _ _ r).2.1 _ m
      by_cases g : A'.goal w
      · obtain ⟨u, ru, gu⟩ := either_left_goal (Q := B') y2 rw' g
        exact ⟨u, ru, .inl ⟨Or.inl ((b _ _ s).1.2 g), gu⟩⟩
      · exact ⟨(w, y2), either_left sa n2 rw' g,
          .inr ⟨s, by rw [show z2 = x2 from e]; exact t⟩⟩
    · obtain ⟨w, rw', s⟩ := (c _ _ t).2.1 _ m
      by_cases g : B'.goal w
      · obtain ⟨u, ru, gu⟩ := either_right_goal (P := A') y1 rw' g
        exact ⟨u, ru, .inl ⟨Or.inr ((c _ _ s).1.2 g), gu⟩⟩
      · exact ⟨(y1, w), either_right sb n1 rw' g,
          .inr ⟨by rw [show z1 = x1 from e]; exact r, s⟩⟩
  have turn : ∀ {A A' : Puzzle} {R : A.Pos → A'.Pos → Prop}, Stretched A A' R →
      Stretched A' A (fun y x => R x y) := fun b y x h =>
    ⟨(b x y h).1.symm, (b x y h).2.2, (b x y h).2.1⟩
  obtain ⟨R, b, r⟩ := h
  obtain ⟨T, c, t⟩ := k
  refine ⟨fun x y => ((either P Q).goal x ∧ (either P' Q').goal y) ∨ (R x.1 y.1 ∧ T x.2 y.2), ?_,
    .inr ⟨r, t⟩⟩
  rintro x y (⟨g, g'⟩ | ⟨r, t⟩)
  · exact ⟨iff_of_true g g', fun x' m => absurd g m.1, fun y' m => absurd g' m.1⟩
  · refine ⟨or_congr (b _ _ r).1 (c _ _ t).1, fun x' m => half sp' sq' b c x x' y r t m,
      fun y' m => ?_⟩
    obtain ⟨x', rx, h⟩ := half sp sq (turn b) (turn c) y y' x r t m
    exact ⟨x', rx, h.imp And.symm id⟩

/-- `Second P Q q u b`: in `andThen P Q q` the position `u` stands for position `b` of `Q`. -/
def Second (P Q : Puzzle) (q : Q.Pos) : P.Pos ⊕ Q.Pos → Q.Pos → Prop
  | .inl x, b => P.goal x ∧ b = q
  | .inr y, b => b = y

theorem second_reach {q : Q.Pos} {b b' : Q.Pos} (h : Reach Q b b') : ∀ u, Second P Q q u b →
    ∃ u', Reach (andThen P Q q) u u' ∧ Second P Q q u' b' := by
  induction h with
  | stay => exact fun u s => ⟨u, .stay _, s⟩
  | step m _ ih =>
    rename_i x y z _
    intro u s
    obtain ⟨u', r, s'⟩ := ih (.inr y) rfl
    refine ⟨u', Reach.step (P := andThen P Q q) ?_ r, s'⟩
    cases u with
    | inl a => exact ⟨s.1, s.2 ▸ m⟩
    | inr a => exact (show x = a from s) ▸ m

theorem first_reach (sp : Stays P) (q : Q.Pos) {a a' : P.Pos} (h : Reach P a a')
    (n : ¬ P.goal a') : Reach (andThen P Q q) (.inl a) (.inl a') := by
  induction h with
  | stay => exact .stay _
  | step m r ih =>
    have now := fun g => n (sp.reach r (sp _ _ g m))
    exact Reach.step (P := andThen P Q q) (q := .inl _) ⟨now, m⟩ (ih n)

theorem first_reach_goal (q : Q.Pos) {a a' : P.Pos} (h : Reach P a a') (g : P.goal a') :
    ∃ x, Reach (andThen P Q q) (.inl a) (.inl x) ∧ P.goal x := by
  induction h with
  | stay => exact ⟨_, .stay _, g⟩
  | step m _ ih =>
    rename_i x y z _
    by_cases gx : P.goal x
    · exact ⟨x, .stay _, gx⟩
    · obtain ⟨w, r, gw⟩ := ih g
      exact ⟨w, Reach.step (P := andThen P Q q) (q := .inl y) ⟨gx, m⟩ r, gw⟩

/-- Joining with "first this, then that" respects sameness. -/
theorem then_same (sp : Stays P) (sp' : Stays P') {p p' q q'}
    (h : SameStretched P p P' p') (k : SameStretched Q q Q' q') :
    SameStretched (andThen P Q q) (.inl p) (andThen P' Q' q') (.inl p') := by
  have half : ∀ {A B A' B' : Puzzle} {R : A.Pos → A'.Pos → Prop} {T : B.Pos → B'.Pos → Prop}
      {q : B.Pos} {q' : B'.Pos}, Stays A' → Stretched A A' R → Stretched B B' T → T q q' →
      ∀ u v u', ((∃ x y, u = .inl x ∧ v = .inl y ∧ R x y) ∨
        ∃ b b', Second A B q u b ∧ Second A' B' q' v b' ∧ T b b') →
      (andThen A B q).move u u' → ∃ v', Reach (andThen A' B' q') v v' ∧
        ((∃ x y, u' = .inl x ∧ v' = .inl y ∧ R x y) ∨
        ∃ b b', Second A B q u' b ∧ Second A' B' q' v' b' ∧ T b b') := by
    intro A B A' B' R T q q' sa b c t0 u v u' rel m
    have late : ∀ {w w' : B.Pos} {y : B'.Pos}, T w y → B.move w w' → Second A' B' q' v y →
        ∃ v', Reach (andThen A' B' q') v v' ∧
          ((∃ x y, Sum.inr w' = .inl x ∧ v' = .inl y ∧ R x y) ∨
          ∃ b b', Second A B q (.inr w') b ∧ Second A' B' q' v' b' ∧ T b b') := by
      intro w w' y t m s
      obtain ⟨y', ry, t'⟩ := (c _ _ t).2.1 _ m
      obtain ⟨v', rv, s'⟩ := second_reach ry v s
      exact ⟨v', rv, .inr ⟨w', y', rfl, s', t'⟩⟩
    cases u with
    | inl x =>
      cases u' with
      | inl x' =>
        rcases rel with ⟨x₀, y, e, rfl, r⟩ | ⟨_, _, s, _⟩
        · cases e
          obtain ⟨y', ry, r'⟩ := (b _ _ r).2.1 _ m.2
          by_cases g : A'.goal y'
          · obtain ⟨z, rz, gz⟩ := first_reach_goal (Q := B') q' ry g
            exact ⟨.inl z, rz, .inr ⟨q, q', ⟨(b _ _ r').1.2 g, rfl⟩, ⟨gz, rfl⟩, t0⟩⟩
          · exact ⟨.inl y', first_reach sa q' ry g, .inl ⟨x', y', rfl, rfl, r'⟩⟩
        · exact absurd s.1 m.1
      | inr w =>
        rcases rel with ⟨x₀, y, e, rfl, r⟩ | ⟨b₁, b₂, s, s', t⟩
        · cases e
          exact late t0 m.2 ⟨(b _ _ r).1.1 m.1, rfl⟩
        · exact late t (s.2 ▸ m.2) s'
    | inr w =>
      cases u' with
      | inl x' => exact m.elim
      | inr w' =>
        rcases rel with ⟨x₀, y, e, _, _⟩ | ⟨b₁, b₂, s, s', t⟩
        · cases e
        · exact late t ((show b₁ = w from s) ▸ m) s'
  have turn : ∀ {A A' : Puzzle} {R : A.Pos → A'.Pos → Prop}, Stretched A A' R →
      Stretched A' A (fun y x => R x y) := fun b y x h =>
    ⟨(b x y h).1.symm, (b x y h).2.2, (b x y h).2.1⟩
  obtain ⟨R, b, r⟩ := h
  obtain ⟨T, c, t0⟩ := k
  refine ⟨fun u v => (∃ x y, u = .inl x ∧ v = .inl y ∧ R x y) ∨
      ∃ b b', Second P Q q u b ∧ Second P' Q' q' v b' ∧ T b b', ?_, .inl ⟨p, p', rfl, rfl, r⟩⟩
  have goals : ∀ {A B : Puzzle} {q : B.Pos} {u b}, Second A B q u b →
      ((andThen A B q).goal u ↔ B.goal b) := by
    intro A B q u b s
    cases u with
    | inl x => exact ⟨fun g => s.2 ▸ g.2, fun g => ⟨s.1, s.2 ▸ g⟩⟩
    | inr y => rw [show b = y from s]; exact Iff.rfl
  intro u v rel
  refine ⟨?_, fun u' m => half sp' b c t0 u v u' rel m, fun v' m => ?_⟩
  · rcases rel with ⟨x, y, rfl, rfl, r⟩ | ⟨b₁, b₂, s, s', t⟩
    · exact and_congr (b _ _ r).1 (c _ _ t0).1
    · exact (goals s).trans ((c _ _ t).1.trans (goals s').symm)
  · obtain ⟨u', ru, h⟩ := half sp (turn b) (turn c) t0 v u v' (by
      rcases rel with ⟨x, y, hu, hv, r⟩ | ⟨b₁, b₂, s, s', t⟩
      · exact .inl ⟨y, x, hv, hu, r⟩
      · exact .inr ⟨b₂, b₁, s', s, t⟩) m
    refine ⟨u', ru, ?_⟩
    rcases h with ⟨y, x, hv, hu, r⟩ | ⟨b₁, b₂, s, s', t⟩
    · exact .inl ⟨x, y, hu, hv, r⟩
    · exact .inr ⟨b₂, b₁, s', s, t⟩

end joins

/-! ### Kinds of joined puzzles -/

/-- A numbering of positions that follows the rule of the ladder gives the kind. -/
theorem to_ladder {P : Puzzle} (D : P.Pos → Prop) (f : P.Pos → Nat) (h : ∀ x, D x →
    (P.goal x ↔ f x = 0) ∧
    (∀ y, P.move x y → D y ∧ (f y = f x ∨ f y + 2 ≤ f x)) ∧
    (∀ c, c + 2 ≤ f x → ∃ y, Reach P x y ∧ D y ∧ f y = c)) {x : P.Pos} (d : D x) :
    SameStretched P x ladder (f x) := by
  refine ⟨fun x n => D x ∧ f x = n, ?_, d, rfl⟩
  rintro x _ ⟨d, rfl⟩
  obtain ⟨g, m, r⟩ := h x d
  refine ⟨g, fun y t => ?_, fun c t => ?_⟩
  · obtain ⟨dy, e | l⟩ := m y t
    · exact ⟨f x, .stay _, dy, e⟩
    · exact ⟨f y, .one l, dy, rfl⟩
  · obtain ⟨y, ry, dy, e⟩ := r c t
    exact ⟨y, ry, dy, e⟩

/-- Two rungs of the ladder side by side, both to be solved. -/
abbrev Two := both ladder ladder

/-- Two rungs of the ladder side by side, one to be solved. -/
abbrev One := either ladder ladder

theorem down {i j : Nat} (h : j = i ∨ j + 2 ≤ i) : Reach ladder i j := by
  rcases h with rfl | h
  · exact .stay _
  · exact .one h

theorem two_down {a b c d : Nat} (h : c = a ∨ c + 2 ≤ a) (k : d = b ∨ d + 2 ≤ b) :
    Reach Two (a, b) (c, d) :=
  (both_left (P := ladder) (Q := ladder) b (down h)).trans
    (both_right (P := ladder) (Q := ladder) c (down k))

theorem one_down {a b c d : Nat} (na : a ≠ 0) (nb : b ≠ 0) (h : c = a ∨ (c ≠ 0 ∧ c + 2 ≤ a))
    (k : d = b ∨ d + 2 ≤ b) : Reach One (a, b) (c, d) := by
  have nc : c ≠ 0 := by omega
  have first : Reach One (a, b) (c, b) :=
    either_left (P := ladder) (Q := ladder) ladder_stays nb (down (by omega)) nc
  refine first.trans ?_
  rcases k with rfl | k
  · exact .stay _
  · exact .one (P := One) ⟨fun g => g.elim (fun g => nc g) (fun g => nb g), .inr ⟨k, rfl⟩⟩

/-- Rule for "solve both" with kind 3: an even kind grows by three, an odd kind stays. -/
def withTrap : Nat × Nat → Nat
  | (0, b) => b
  | (1, _) => 1
  | (_, b) => if b % 2 = 0 then b + 3 else b

theorem both_three (b : Nat) : SameStretched Two ((3 : Nat), b) ladder (if b % 2 = 0 then b + 3 else b) := by
  refine to_ladder (P := Two) (fun x => (show Nat from x.1) = 0 ∨ (show Nat from x.1) = 1 ∨
    (show Nat from x.1) = 3) withTrap ?_ (x := ((3 : Nat), b)) (.inr (.inr rfl))
  rintro ⟨(a : Nat), (b : Nat)⟩ d
  have move : ∀ y, Two.move (a, b) y → ∃ a' b' : Nat, y = (a', b') ∧
      ((a' + 2 ≤ a ∧ b' = b) ∨ (b' + 2 ≤ b ∧ a' = a)) := by
    rintro ⟨a', b'⟩ m
    exact ⟨a', b', rfl, m⟩
  have goal : Two.goal (a, b) ↔ a = 0 ∧ b = 0 := Iff.rfl
  rcases d with (rfl : a = 0) | (rfl : a = 1) | (rfl : a = 3)
  · refine ⟨?_, fun y m => ?_, fun c l => ⟨((0 : Nat), c), two_down (.inl rfl) (.inr l), .inl rfl, rfl⟩⟩
    · rw [goal]; exact ⟨And.right, fun h => ⟨rfl, h⟩⟩
    · obtain ⟨a', b', rfl, m⟩ := move y m
      obtain rfl : a' = 0 := by omega
      exact ⟨.inl rfl, show b' = b ∨ b' + 2 ≤ b by omega⟩
  · refine ⟨?_, fun y m => ?_, fun c l => ?_⟩
    · rw [goal]; exact ⟨fun h => absurd h.1 (by omega), fun h => absurd (show 1 = 0 from h) (by omega)⟩
    · obtain ⟨a', b', rfl, m⟩ := move y m
      obtain rfl : a' = 1 := by omega
      exact ⟨.inr (.inl rfl), .inl rfl⟩
    · exact absurd (show c + 2 ≤ 1 from l) (by omega)
  · have val : ∀ b, withTrap (3, b) = if b % 2 = 0 then b + 3 else b := fun _ => rfl
    refine ⟨?_, fun y m => ?_, fun c l => ?_⟩
    · rw [goal, val]; split <;> omega
    · obtain ⟨a', b', rfl, m⟩ := move y m
      rw [val]
      have h : a' = 0 ∨ a' = 1 ∨ a' = 3 := by omega
      rcases h with rfl | rfl | rfl
      · refine ⟨.inl rfl, ?_⟩
        show b' = _ ∨ b' + 2 ≤ _
        split <;> omega
      · refine ⟨.inr (.inl rfl), ?_⟩
        show 1 = _ ∨ 1 + 2 ≤ _
        split <;> omega
      · refine ⟨.inr (.inr rfl), ?_⟩
        rw [val]
        split <;> split <;> omega
    · rw [val] at l
      by_cases h1 : c = b ∨ c + 2 ≤ b
      · exact ⟨((0 : Nat), c), two_down (.inr (by omega)) h1, .inl rfl, rfl⟩
      · by_cases h2 : c = 1
        · subst h2
          exact ⟨((1 : Nat), b), two_down (.inr (by omega)) (.inl rfl), .inr (.inl rfl), rfl⟩
        · have even : b % 2 = 0 := by
            refine Classical.byContradiction fun o => ?_
            rw [if_neg o] at l
            omega
          rw [if_pos even] at l
          refine ⟨((3 : Nat), c - 3), two_down (.inl rfl) (by omega), .inr (.inr rfl), ?_⟩
          rw [val, if_pos (by omega)]
          omega

/-- Rule for "solve either" with kind 4: an odd kind grows by three, an even kind stays. -/
def withFork : Nat × Nat → Nat
  | (0, _) => 0
  | (1, b) => b
  | (2, b) => if b = 0 then 0 else 2
  | (_, b) => if b % 2 = 0 then b else b + 3

theorem either_four (b : Nat) :
    SameStretched One ((4 : Nat), b) ladder (if b % 2 = 0 then b else b + 3) := by
  refine to_ladder (P := One) (fun x => (show Nat from x.1) = 0 ∨ (show Nat from x.1) = 1 ∨
    (show Nat from x.1) = 2 ∨ (show Nat from x.1) = 4) withFork ?_ (x := ((4 : Nat), b))
    (.inr (.inr (.inr rfl)))
  rintro ⟨(a : Nat), (b : Nat)⟩ d
  have move : ∀ y, One.move (a, b) y → ∃ a' b' : Nat, y = (a', b') ∧ a ≠ 0 ∧ b ≠ 0 ∧
      ((a' + 2 ≤ a ∧ b' = b) ∨ (b' + 2 ≤ b ∧ a' = a)) := by
    rintro ⟨a', b'⟩ m
    exact ⟨a', b', rfl, fun h => m.1 (.inl h), fun h => m.1 (.inr h), m.2⟩
  have goal : One.goal (a, b) ↔ a = 0 ∨ b = 0 := Iff.rfl
  have val : ∀ b, withFork (4, b) = if b % 2 = 0 then b else b + 3 := fun _ => rfl
  have val2 : ∀ b, withFork (2, b) = if b = 0 then 0 else 2 := fun _ => rfl
  rcases d with (rfl : a = 0) | (rfl : a = 1) | (rfl : a = 2) | (rfl : a = 4)
  · refine ⟨?_, fun y m => ?_, fun c l => ?_⟩
    · rw [goal]; exact ⟨fun _ => rfl, fun _ => .inl rfl⟩
    · obtain ⟨_, _, _, h, _⟩ := move y m
      exact absurd rfl h
    · exact absurd (show c + 2 ≤ 0 from l) (by omega)
  · refine ⟨?_, fun y m => ?_, fun c l => ?_⟩
    · rw [goal]
      exact ⟨fun h => h.elim (fun h => absurd h (by omega)) id, .inr⟩
    · obtain ⟨a', b', rfl, _, _, m⟩ := move y m
      obtain rfl : a' = 1 := by omega
      exact ⟨.inr (.inl rfl), show b' = b ∨ b' + 2 ≤ b by omega⟩
    · have l' : c + 2 ≤ b := l
      exact ⟨((1 : Nat), c), one_down (by omega) (by omega) (.inl rfl) (.inr l'), .inr (.inl rfl), rfl⟩
  · refine ⟨?_, fun y m => ?_, fun c l => ?_⟩
    · rw [goal, val2]; split <;> omega
    · obtain ⟨a', b', rfl, _, nb, m⟩ := move y m
      rw [val2, if_neg nb]
      have h : a' = 0 ∨ a' = 2 := by omega
      rcases h with rfl | rfl
      · exact ⟨.inl rfl, .inr (show 0 + 2 ≤ 2 by omega)⟩
      · refine ⟨.inr (.inr (.inl rfl)), ?_⟩
        rw [val2]
        split <;> omega
    · rw [val2] at l
      have nb : b ≠ 0 := by intro h; rw [if_pos h] at l; omega
      rw [if_neg nb] at l
      obtain rfl : c = 0 := by omega
      refine ⟨((0 : Nat), b), ?_, .inl rfl, rfl⟩
      exact .one (P := One) ⟨fun g => g.elim (fun g => absurd (show 2 = 0 from g) (by omega))
        (fun g => nb g), .inl ⟨show 0 + 2 ≤ 2 by omega, rfl⟩⟩
  · refine ⟨?_, fun y m => ?_, fun c l => ?_⟩
    · rw [goal, val]; split <;> omega
    · obtain ⟨a', b', rfl, _, _, m⟩ := move y m
      rw [val]
      have h : a' = 0 ∨ a' = 1 ∨ a' = 2 ∨ a' = 4 := by omega
      rcases h with rfl | rfl | rfl | rfl
      · refine ⟨.inl rfl, ?_⟩
        show 0 = _ ∨ 0 + 2 ≤ _
        split <;> omega
      · refine ⟨.inr (.inl rfl), ?_⟩
        show b' = _ ∨ b' + 2 ≤ _
        split <;> omega
      · refine ⟨.inr (.inr (.inl rfl)), ?_⟩
        rw [val2]
        split <;> split <;> omega
      · refine ⟨.inr (.inr (.inr rfl)), ?_⟩
        rw [val]
        split <;> split <;> omega
    · rw [val] at l
      have nb : b ≠ 0 := by rintro rfl; rw [if_pos rfl] at l; omega
      by_cases h1 : c = b ∨ c + 2 ≤ b
      · exact ⟨((1 : Nat), c), one_down (by omega) nb (.inr (by omega)) h1, .inr (.inl rfl), rfl⟩
      · have odd : ¬ b % 2 = 0 := by
          intro e
          rw [if_pos e] at l
          omega
        rw [if_neg odd] at l
        by_cases h2 : c = 2
        · subst h2
          refine ⟨((2 : Nat), b), one_down (by omega) nb (.inr (by omega)) (.inl rfl),
            .inr (.inr (.inl rfl)), ?_⟩
          rw [val2, if_neg nb]
        · by_cases h0 : c = 0
          · subst h0
            refine ⟨((0 : Nat), b), ?_, .inl rfl, rfl⟩
            exact .one (P := One) ⟨fun g => g.elim (fun g => absurd (show 4 = 0 from g) (by omega))
              (fun g => nb g), .inl ⟨show 0 + 2 ≤ 4 by omega, rfl⟩⟩
          · refine ⟨((4 : Nat), c - 3), one_down (by omega) nb (.inl rfl) (by omega),
              .inr (.inr (.inr rfl)), ?_⟩
            rw [val, if_neg (by omega)]
            omega

/-- "First this, then that" when the first puzzle has kind 2 or 3. -/
theorem then_small (q n m : Nat) (hm : m = 2 ∨ m = 3) (hq : 2 ≤ q) (hn : q = n ∨ q + 2 ≤ n)
    (h1 : m = 3 → 3 ≤ n) (hc : ∀ c, c + 2 ≤ n → c = q ∨ c + 2 ≤ q ∨ (c = 1 ∧ m = 3)) :
    SameStretched (andThen ladder ladder q) (.inl m) ladder n := by
  let f : Nat ⊕ Nat → Nat := fun
    | .inl a => if a = 0 then q else if a = 1 then 1 else n
    | .inr b => b
  let D : Nat ⊕ Nat → Prop := fun
    | .inl a => a = 0 ∨ a = 1 ∨ a = m
    | .inr _ => True
  have f0 : f (.inl 0) = q := rfl
  have f1 : f (.inl 1) = 1 := rfl
  have fm : f (.inl m) = n := by
    show (if m = 0 then q else if m = 1 then 1 else n) = n
    rw [if_neg (by omega), if_neg (by omega)]
  have key := to_ladder (P := andThen ladder ladder q) D f ?_ (x := .inl m) (.inr (.inr rfl))
  · rw [fm] at key; exact key
  rintro ((a : Nat) | (b : Nat)) d
  · have goal : (andThen ladder ladder q).goal (.inl a) ↔ a = 0 ∧ q = 0 := Iff.rfl
    have to0 : a = m → Reach (andThen ladder ladder q) (.inl a) (.inl (0 : Nat)) := fun e =>
      .one (P := andThen ladder ladder q) ⟨fun g => absurd (show a = 0 from g) (by omega),
        show 0 + 2 ≤ a by omega⟩
    have late : ∀ c, c + 2 ≤ q →
        Reach (andThen ladder ladder q) (.inl (0 : Nat)) (.inr (c : Nat)) := fun c l =>
      .one (P := andThen ladder ladder q) ⟨show (0 : Nat) = 0 from rfl, l⟩
    refine ⟨?_, ?_, fun c l => ?_⟩
    · rw [goal]
      rcases d with rfl | rfl | rfl
      · rw [f0]; omega
      · rw [f1]; omega
      · rw [fm]; omega
    · rintro ((a' : Nat) | (b : Nat)) t
      · have na : ¬ a = 0 := t.1
        have l : a' + 2 ≤ a := t.2
        rcases d with rfl | rfl | rfl
        · omega
        · omega
        · rw [fm]
          have h : a' = 0 ∨ (a' = 1 ∧ a = 3) := by omega
          rcases h with rfl | ⟨rfl, e⟩
          · exact ⟨.inl rfl, hn⟩
          · exact ⟨.inr (.inl rfl), .inr (h1 e)⟩
      · obtain rfl : a = 0 := t.1
        exact ⟨trivial, .inr t.2⟩
    · rcases d with rfl | rfl | rfl
      · exact ⟨.inr c, late c l, trivial, rfl⟩
      · exact absurd (show c + 2 ≤ 1 from l) (by omega)
      · rw [fm] at l
        rcases hc c l with rfl | l' | ⟨rfl, e⟩
        · exact ⟨.inl (0 : Nat), to0 rfl, .inl rfl, rfl⟩
        · exact ⟨.inr c, (to0 rfl).trans (late c l'), trivial, rfl⟩
        · refine ⟨.inl (1 : Nat), ?_, .inr (.inl rfl), rfl⟩
          exact .one (P := andThen ladder ladder q)
            ⟨fun g => absurd (show a = 0 from g) (by omega), show 1 + 2 ≤ a by omega⟩
  · exact ⟨Iff.rfl, fun y t => match y, t with
      | .inl _, t => t.elim
      | .inr _, t => ⟨trivial, .inr t⟩,
      fun c l => ⟨.inr c, .one (P := andThen ladder ladder q) l, trivial, rfl⟩⟩

/-- A walk beside a walk, both to be solved, is a walk. -/
theorem both_walks : SameStretched Two ((2 : Nat), (2 : Nat)) ladder (2 : Nat) := by
  refine same_ladder (both_stays ladder_stays ladder_stays) ((kind_two _).2 ⟨?_, ?_⟩)
  · exact fun g => absurd (show 2 = 0 from g.1) (by omega)
  · intro z r
    have inv : ∀ {x y : Two.Pos}, Reach Two x y → (show Nat from x.1) % 2 = 0 →
        (show Nat from x.2) % 2 = 0 → (show Nat from x.1) ≤ 2 → (show Nat from x.2) ≤ 2 →
        (show Nat from y.1) % 2 = 0 ∧ (show Nat from y.2) % 2 = 0 := by
      intro x y r
      induction r with
      | stay => exact fun a b _ _ => ⟨a, b⟩
      | step m _ ih =>
        rename_i u v w _
        obtain ⟨(u1 : Nat), (u2 : Nat)⟩ := u
        obtain ⟨(v1 : Nat), (v2 : Nat)⟩ := v
        intro (a : u1 % 2 = 0) (b : u2 % 2 = 0) (c : u1 ≤ 2) (d : u2 ≤ 2)
        have m' : (v1 + 2 ≤ u1 ∧ v2 = u2) ∨ (v2 + 2 ≤ u2 ∧ v1 = u1) := m
        exact ih (show v1 % 2 = 0 by omega) (show v2 % 2 = 0 by omega) (show v1 ≤ 2 by omega)
          (show v2 ≤ 2 by omega)
    obtain ⟨(z1 : Nat), (z2 : Nat)⟩ := z
    have h : z1 % 2 = 0 ∧ z2 % 2 = 0 := inv r (show 2 % 2 = 0 from rfl) (show 2 % 2 = 0 from rfl)
      (show 2 ≤ 2 by omega) (show 2 ≤ 2 by omega)
    exact ⟨((0 : Nat), (0 : Nat)), two_down (by omega) (by omega), rfl, rfl⟩

/-- A walk beside a walk, one to be solved, is a walk. -/
theorem either_walks : SameStretched One ((2 : Nat), (2 : Nat)) ladder (2 : Nat) := by
  refine to_ladder (P := One) (fun x => ((show Nat from x.1) = 0 ∨ (show Nat from x.1) = 2) ∧
    ((show Nat from x.2) = 0 ∨ (show Nat from x.2) = 2))
    (fun x => if (show Nat from x.1) = 0 ∨ (show Nat from x.2) = 0 then 0 else 2) ?_
    (x := ((2 : Nat), (2 : Nat))) ⟨.inr rfl, .inr rfl⟩
  rintro ⟨(a : Nat), (b : Nat)⟩ d
  have d' : (a = 0 ∨ a = 2) ∧ (b = 0 ∨ b = 2) := d
  refine ⟨?_, ?_, fun c l => ?_⟩
  · show a = 0 ∨ b = 0 ↔ (if a = 0 ∨ b = 0 then 0 else 2) = 0
    split <;> omega
  · rintro ⟨(x : Nat), (y : Nat)⟩ m
    have m' : ¬ (a = 0 ∨ b = 0) ∧ ((x + 2 ≤ a ∧ y = b) ∨ (y + 2 ≤ b ∧ x = a)) := m
    refine ⟨show (x = 0 ∨ x = 2) ∧ (y = 0 ∨ y = 2) by omega, ?_⟩
    show (if x = 0 ∨ y = 0 then 0 else 2) = (if a = 0 ∨ b = 0 then 0 else 2) ∨
      (if x = 0 ∨ y = 0 then 0 else 2) + 2 ≤ (if a = 0 ∨ b = 0 then 0 else 2)
    split <;> split <;> omega
  · have l' : c + 2 ≤ (if a = 0 ∨ b = 0 then 0 else 2) := l
    split at l'
    · omega
    · rename_i n
      obtain rfl : c = 0 := by omega
      exact ⟨((0 : Nat), b), .one (P := One) ⟨n, .inl ⟨show 0 + 2 ≤ a by omega, rfl⟩⟩,
        ⟨.inl rfl, d'.2⟩, rfl⟩

/-- A trap beside a trap, one to be solved, is a trap. -/
theorem either_traps : SameStretched One ((3 : Nat), (3 : Nat)) ladder (3 : Nat) := by
  refine to_ladder (P := One)
    (fun x => ((show Nat from x.1) = 0 ∨ (show Nat from x.1) = 1 ∨ (show Nat from x.1) = 3) ∧
    ((show Nat from x.2) = 0 ∨ (show Nat from x.2) = 1 ∨ (show Nat from x.2) = 3))
    (fun x => if (show Nat from x.1) = 0 ∨ (show Nat from x.2) = 0 then 0 else
      if (show Nat from x.1) = 1 ∧ (show Nat from x.2) = 1 then 1 else 3) ?_
    (x := ((3 : Nat), (3 : Nat))) ⟨.inr (.inr rfl), .inr (.inr rfl)⟩
  rintro ⟨(a : Nat), (b : Nat)⟩ d
  have d' : (a = 0 ∨ a = 1 ∨ a = 3) ∧ (b = 0 ∨ b = 1 ∨ b = 3) := d
  refine ⟨?_, ?_, fun c l => ?_⟩
  · show a = 0 ∨ b = 0 ↔ (if a = 0 ∨ b = 0 then 0 else if a = 1 ∧ b = 1 then 1 else 3) = 0
    split
    · omega
    · split <;> omega
  · rintro ⟨(x : Nat), (y : Nat)⟩ m
    have m' : ¬ (a = 0 ∨ b = 0) ∧ ((x + 2 ≤ a ∧ y = b) ∨ (y + 2 ≤ b ∧ x = a)) := m
    refine ⟨show (x = 0 ∨ x = 1 ∨ x = 3) ∧ (y = 0 ∨ y = 1 ∨ y = 3) by omega, ?_⟩
    show (if x = 0 ∨ y = 0 then 0 else if x = 1 ∧ y = 1 then 1 else 3) =
        (if a = 0 ∨ b = 0 then 0 else if a = 1 ∧ b = 1 then 1 else 3) ∨
      (if x = 0 ∨ y = 0 then 0 else if x = 1 ∧ y = 1 then 1 else 3) + 2 ≤
        (if a = 0 ∨ b = 0 then 0 else if a = 1 ∧ b = 1 then 1 else 3)
    rw [if_neg m'.1]
    split
    · split <;> omega
    · split <;> split <;> omega
  · have l' : c + 2 ≤ (if a = 0 ∨ b = 0 then 0 else if a = 1 ∧ b = 1 then 1 else 3) := l
    split at l'
    · omega
    · rename_i n
      split at l'
      · omega
      · rename_i n'
        have h : c = 0 ∨ c = 1 := by omega
        rcases h with rfl | rfl
        · by_cases e : a = 3
          · exact ⟨((0 : Nat), b), .one (P := One) ⟨n, .inl ⟨show 0 + 2 ≤ a by omega, rfl⟩⟩,
              ⟨.inl rfl, d'.2⟩, rfl⟩
          · refine ⟨(a, (0 : Nat)), .one (P := One) ⟨n, .inr ⟨show 0 + 2 ≤ b by omega, rfl⟩⟩,
              ⟨d'.1, .inl rfl⟩, ?_⟩
            show (if a = 0 ∨ 0 = 0 then 0 else if a = 1 ∧ 0 = 1 then 1 else 3) = 0
            rw [if_pos (.inr rfl)]
        · exact ⟨((1 : Nat), (1 : Nat)), one_down (by omega) (by omega) (by omega) (by omega),
            ⟨.inr (.inl rfl), .inr (.inl rfl)⟩, rfl⟩

/-! ### Two raw parts -/

/-- One move and it is solved. -/
def walk : Puzzle := ⟨Bool, fun a b => a = false ∧ b = true, fun a => a = true⟩

/-- One move and it is solved or lost for good. `none` is the start. -/
def trap : Puzzle := ⟨Option Bool, fun a b => a = none ∧ b ≠ none, fun a => a = some true⟩

theorem walk_stays : Stays walk := fun _ _ g m => absurd (m.1.symm.trans g) (by decide)
theorem trap_stays : Stays trap := fun _ _ g m => absurd (m.1.symm.trans g) (by decide)

theorem walk_kind : Kind walk 2 false := by
  refine (kind_two _).2 ⟨(by decide : ¬ (false = true)), fun q r => ⟨true, ?_, rfl⟩⟩
  cases q with
  | true => exact .stay _
  | false => exact .one ⟨rfl, rfl⟩

theorem trap_kind : Kind trap 3 none := by
  have leave : ∀ {x y : trap.Pos}, Reach trap x y → x ≠ none → y = x := by
    intro x y r n
    cases r with
    | stay => rfl
    | step m _ => exact absurd m.1 n
  have lost : Kind trap 1 (some false) := (kind_one _).2 fun ⟨q, r, g⟩ => by
    have e := leave r (by intro h; cases h)
    have g' : q = some true := g
    rw [e] at g'
    cases g'
  rw [kind_succ]
  refine ⟨fun g => (nomatch (show (none : Option Bool) = some true from g)), fun m l => ?_, ?_⟩
  · have h : m = 0 ∨ m = 1 := by omega
    rcases h with rfl | rfl
    · exact ⟨some true, .one ⟨rfl, by intro h; cases h⟩, (kind_zero _).2 rfl⟩
    · exact ⟨some false, .one ⟨rfl, by intro h; cases h⟩, lost⟩
  · rintro ⟨q, _, k⟩
    have k' := (kind_two q).1 k
    match q with
    | none =>
      obtain ⟨g, r, h⟩ := k'.2 (some false) (.one ⟨rfl, by intro h; cases h⟩)
      exact (kind_one _).1 lost ⟨g, r, h⟩
    | some false =>
      obtain ⟨g, r, h⟩ := k'.2 (some false) (.stay _)
      exact (kind_one _).1 lost ⟨g, r, h⟩
    | some true => exact k'.1 rfl

/-- A plan for joining walks and traps. -/
inductive Plan
  | walk
  | trap
  | both (a b : Plan)
  | either (a b : Plan)
  | andThen (a b : Plan)

/-- The puzzle that a plan describes, with its start. -/
def Plan.build : Plan → (P : Puzzle) × P.Pos
  | .walk => ⟨FairMoves.walk, false⟩
  | .trap => ⟨FairMoves.trap, none⟩
  | .both a b => ⟨FairMoves.both a.build.1 b.build.1, (a.build.2, b.build.2)⟩
  | .either a b => ⟨FairMoves.either a.build.1 b.build.1, (a.build.2, b.build.2)⟩
  | .andThen a b => ⟨FairMoves.andThen a.build.1 b.build.1 b.build.2, .inl a.build.2⟩

theorem Plan.stays (a : Plan) : Stays a.build.1 := by
  induction a with
  | walk => exact walk_stays
  | trap => exact trap_stays
  | both a b ha hb => exact both_stays ha hb
  | either a b _ _ => exact either_stays
  | andThen a b _ hb => exact then_stays hb _

/-- The plan builds kind `n`. -/
def Plan.Gives (a : Plan) (n : Nat) : Prop := SameStretched a.build.1 a.build.2 ladder n

theorem walk_gives : Plan.walk.Gives 2 := same_ladder walk_stays walk_kind
theorem trap_gives : Plan.trap.Gives 3 := same_ladder trap_stays trap_kind

theorem both_gives {a b : Plan} {m n k : Nat} (h : a.Gives m) (h' : b.Gives n)
    (t : SameStretched Two (m, n) ladder k) : (Plan.both a b).Gives k := (both_same h h').trans t

theorem either_gives {a b : Plan} {m n k : Nat} (h : a.Gives m) (h' : b.Gives n)
    (t : SameStretched One (m, n) ladder k) : (Plan.either a b).Gives k :=
  (either_same a.stays b.stays ladder_stays ladder_stays h h').trans t

theorem then_gives {a b : Plan} {m n k : Nat} (h : a.Gives m) (h' : b.Gives n)
    (t : SameStretched (andThen ladder ladder n) (.inl m) ladder k) : (Plan.andThen a b).Gives k :=
  (then_same a.stays ladder_stays h h').trans t

/-- A trap and then a walk: one decision, after which nothing can go wrong. -/
def fork : Plan := .andThen .trap .walk

theorem fork_gives : fork.Gives 4 :=
  then_gives trap_gives walk_gives (then_small 2 4 3 (.inr rfl) (by omega) (.inr (by omega))
    (by omega) (by omega))

/-- **Every kind from 2 on is built from walks and traps.** -/
theorem every_kind_built (n : Nat) (h : 2 ≤ n) : ∃ a : Plan, a.Gives n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h2 : n = 2
    · exact ⟨.walk, h2 ▸ walk_gives⟩
    by_cases h3 : n = 3
    · exact ⟨.trap, h3 ▸ trap_gives⟩
    by_cases h4 : n = 4
    · exact ⟨fork, h4 ▸ fork_gives⟩
    obtain ⟨a, g⟩ := ih (n - 3) (by omega) (by omega)
    by_cases even : n % 2 = 0
    · refine ⟨.either fork a, either_gives fork_gives g ?_⟩
      have := either_four (n - 3)
      rw [if_neg (by omega), show n - 3 + 3 = n by omega] at this
      exact this
    · refine ⟨.both .trap a, both_gives trap_gives g ?_⟩
      have := both_three (n - 3)
      rw [if_pos (by omega), show n - 3 + 3 = n by omega] at this
      exact this

/-- **Two raw parts.** Every finite puzzle that stays solved, is not solved yet and can be solved is
up to stretching put together from walks and traps. -/
theorem two_raw_parts {P : Puzzle} (f : Finite P) (s : Stays P) (p : P.Pos) (n : ¬ P.goal p)
    (can : ∃ g, Reach P p g ∧ P.goal g) :
    ∃ a : Plan, SameStretched P p a.build.1 a.build.2 := by
  obtain ⟨k, h⟩ := finite_kind f p
  have big : 2 ≤ k := by
    refine Classical.byContradiction fun small => ?_
    have h01 : k = 0 ∨ k = 1 := by omega
    rcases h01 with rfl | rfl
    · exact n ((kind_zero p).1 h)
    · exact (kind_one p).1 h can
  obtain ⟨a, g⟩ := every_kind_built k big
  exact ⟨a, (same_ladder s h).trans g.symm⟩

def Plan.NoTrap : Plan → Prop
  | .walk => True
  | .trap => False
  | .both a b | .either a b | .andThen a b => a.NoTrap ∧ b.NoTrap

def Plan.NoWalk : Plan → Prop
  | .walk => False
  | .trap => True
  | .both a b | .either a b | .andThen a b => a.NoWalk ∧ b.NoWalk

/-- Walks alone give kind 2 only. -/
theorem only_walks (a : Plan) (h : a.NoTrap) : a.Gives 2 := by
  induction a with
  | walk => exact walk_gives
  | trap => exact h.elim
  | both a b ha hb => exact both_gives (ha h.1) (hb h.2) both_walks
  | either a b ha hb => exact either_gives (ha h.1) (hb h.2) either_walks
  | andThen a b ha hb =>
    exact then_gives (ha h.1) (hb h.2) (then_small 2 2 2 (.inl rfl) (by omega) (.inl rfl)
      (by omega) (by omega))

/-- Traps alone give kind 3 only. -/
theorem only_traps (a : Plan) (h : a.NoWalk) : a.Gives 3 := by
  induction a with
  | walk => exact h.elim
  | trap => exact trap_gives
  | both a b ha hb => exact both_gives (ha h.1) (hb h.2) (both_three 3)
  | either a b ha hb => exact either_gives (ha h.1) (hb h.2) either_traps
  | andThen a b ha hb =>
    exact then_gives (ha h.1) (hb h.2) (then_small 3 3 3 (.inr rfl) (by omega) (.inl rfl)
      (by omega) (by omega))

/-! ### Solve-both alone: four raw rows -/

/-- Rule for "solve both" with the kinds 0, 1, 2, 3, 4, 6. -/
def withSix (a b : Nat) : Nat :=
  if a = 0 then b else if a = 1 then 1
  else if a = 2 then (if b % 3 = 0 then b + 2 else b)
  else if a = 3 then (if b % 2 = 0 then b + 3 else b)
  else if a = 4 then (if b % 3 = 0 then b + 4 else if b % 3 = 1 then b else b + 2)
  else (if b = 0 then 6 else if b = 1 then 1 else b + 6)

/-- **A box of kind 6 beside any other adds six**, if both have to be solved. -/
theorem both_rows (a b : Nat) (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6) :
    SameStretched Two (a, b) ladder (withSix a b) := by
  let f : Nat × Nat → Nat := fun x => withSix x.1 x.2
  let D : Nat × Nat → Prop := fun x =>
    x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 ∨ x.1 = 6
  refine to_ladder (P := Two) D f ?_ (x := (a, b)) ha
  clear ha a b
  have f0 : ∀ b, withSix 0 b = b := fun _ => rfl
  have f1 : ∀ b, withSix 1 b = 1 := fun _ => rfl
  have f2 : ∀ b, withSix 2 b = if b % 3 = 0 then b + 2 else b := fun _ => rfl
  have f3 : ∀ b, withSix 3 b = if b % 2 = 0 then b + 3 else b := fun _ => rfl
  have f4 : ∀ b, withSix 4 b = if b % 3 = 0 then b + 4 else if b % 3 = 1 then b else b + 2 :=
    fun _ => rfl
  have f6 : ∀ b, withSix 6 b = if b = 0 then 6 else if b = 1 then 1 else b + 6 := fun _ => rfl
  rintro ⟨(a : Nat), (b : Nat)⟩ (d : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6)
  refine ⟨?_, ?_, fun c l => ?_⟩
  · show a = 0 ∧ b = 0 ↔ withSix a b = 0
    rcases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; split <;> omega
    · rw [f3]; split <;> omega
    · rw [f4]; split
      · omega
      · split <;> omega
    · rw [f6]; split
      · omega
      · split <;> omega
  · rintro ⟨(x : Nat), (y : Nat)⟩ m
    have m' : (x + 2 ≤ a ∧ y = b) ∨ (y + 2 ≤ b ∧ x = a) := m
    have dx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 := by omega
    refine ⟨dx, ?_⟩
    show withSix x y = withSix a b ∨ withSix x y + 2 ≤ withSix a b
    rcases m' with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · have h : (x = 0 ∧ 2 ≤ a) ∨ (x = 1 ∧ 3 ≤ a) ∨ (x = 2 ∧ 4 ≤ a) ∨ (x = 3 ∧ a = 6) ∨
          (x = 4 ∧ a = 6) := by omega
      have g2 : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 6 := by omega
      clear d dx D f
      rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases g2 with rfl | rfl | rfl | rfl <;> simp only [f0, f2, f3, f4, f6] <;>
          repeat' split
        all_goals omega
      · rcases g2 with rfl | rfl | rfl | rfl <;> simp only [f1, f2, f3, f4, f6] <;>
          repeat' split
        all_goals omega
      · rcases g2 with rfl | rfl | rfl | rfl <;> simp only [f2, f3, f4, f6] <;>
          repeat' split
        all_goals omega
      · simp only [f3, f6]
        repeat' split
        all_goals omega
      · simp only [f4, f6]
        repeat' split
        all_goals omega
    · clear dx D f
      rcases d with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [f0, f1, f2, f3, f4, f6] <;> repeat' split
      all_goals first | exact .inl trivial | omega
  · have l' : c + 2 ≤ withSix a b := l
    have use : ∀ x y : Nat, (x = a ∨ x + 2 ≤ a) → (y = b ∨ y + 2 ≤ b) → withSix x y = c →
        ∃ z, Reach Two (a, b) z ∧ D z ∧ f z = c := fun x y h k e =>
      ⟨(x, y), two_down h k, show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 by omega, e⟩
    have low : a ≠ 1 → c = b ∨ c + 2 ≤ b → ∃ z, Reach Two (a, b) z ∧ D z ∧ f z = c :=
      fun na h => use 0 c (by omega) h (f0 c)
    rcases d with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [f0] at l'
      exact low (by omega) (by omega)
    · rw [f1] at l'; omega
    · rw [f2] at l'
      by_cases h : c = b ∨ c + 2 ≤ b
      · exact low (by omega) h
      · split at l'
        · refine use 2 (b - 3) (.inl rfl) (by omega) ?_
          rw [f2, if_pos (by omega)]; omega
        · omega
    · rw [f3] at l'
      by_cases h : c = b ∨ c + 2 ≤ b
      · exact low (by omega) h
      · split at l'
        · by_cases h1 : c = 1
          · exact use 1 b (by omega) (.inl rfl) (by rw [f1]; omega)
          · refine use 3 (c - 3) (.inl rfl) (by omega) ?_
            rw [f3, if_pos (by omega)]; omega
        · omega
    · rw [f4] at l'
      by_cases h : c = b ∨ c + 2 ≤ b
      · exact low (by omega) h
      · by_cases h1 : c = 1
        · exact use 1 b (by omega) (.inl rfl) (by rw [f1]; omega)
        · split at l'
          · by_cases h2 : c = b + 2
            · refine use 2 b (by omega) (.inl rfl) ?_
              rw [f2, if_pos (by omega)]; omega
            · by_cases h3 : c = b + 1
              · refine use 4 (b - 3) (.inl rfl) (by omega) ?_
                rw [f4, if_pos (by omega)]; omega
              · refine use 2 (b - 3) (by omega) (by omega) ?_
                rw [f2, if_pos (by omega)]; omega
          · split at l'
            · omega
            · refine use 4 (b - 5) (.inl rfl) (by omega) ?_
              rw [f4, if_pos (by omega)]; omega
    · rw [f6] at l'
      by_cases h : c = b ∨ c + 2 ≤ b
      · exact low (by omega) h
      · by_cases h1 : c = 1
        · exact use 1 b (by omega) (.inl rfl) (by rw [f1]; omega)
        · by_cases small : c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 6
          · have hb : b ≠ 1 := by
              rintro rfl
              rw [if_neg (by omega), if_pos rfl] at l'
              omega
            by_cases c6 : c = 6 ∧ b = 0
            · rw [if_pos c6.2] at l'; omega
            · refine use c 0 (by omega) (by omega) ?_
              rcases small with rfl | rfl | rfl | rfl | rfl <;> rfl
          · rw [if_neg (by rintro rfl; rw [if_pos rfl] at l'; omega)] at l'
            have hb : b ≠ 1 := by
              rintro rfl
              rw [if_pos rfl] at l'
              omega
            rw [if_neg hb] at l'
            by_cases h5 : c = 5
            · subst h5
              by_cases b3 : b = 3
              · exact use 2 3 (by omega) (by omega) rfl
              · exact use 3 2 (by omega) (by omega) rfl
            · by_cases h7 : c = 7
              · subst h7
                by_cases b4 : b = 4 ∨ 6 ≤ b
                · exact use 3 4 (by omega) (by omega) rfl
                · exact use 4 3 (by omega) (by omega) rfl
              · refine use 6 (c - 6) (.inl rfl) (by omega) ?_
                rw [f6, if_neg (by omega), if_neg (by omega)]; omega

/-- Kinds that arise from the kinds 2, 3, 4 and 6 when puzzles stand side by side and all of them
have to be solved. -/
inductive Row : Nat → Prop
  | raw {n} : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 → Row n
  | beside {m n k : Nat} : Row m → Row n → SameStretched Two (m, n) ladder k → Row k

/-- **Four raw rows.** Solve-both alone gives every kind from 2 on. -/
theorem rows_of_four (n : Nat) (h : 2 ≤ n) : Row n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases raw : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6
    · exact .raw raw
    · by_cases h5 : n = 5
      · exact .beside (.raw (.inl rfl)) (.raw (.inr (.inl rfl))) (h5 ▸ both_rows 2 3 (by omega))
      · by_cases h7 : n = 7
        · exact .beside (.raw (.inr (.inl rfl))) (.raw (.inr (.inr (.inl rfl))))
            (h7 ▸ both_rows 3 4 (by omega))
        · have t := both_rows 6 (n - 6) (by omega)
          rw [show withSix 6 (n - 6) = n by
            show (if n - 6 = 0 then 6 else if n - 6 = 1 then 1 else n - 6 + 6) = n
            rw [if_neg (by omega), if_neg (by omega)]; omega] at t
          exact .beside (.raw (by omega)) (ih (n - 6) (by omega) (by omega)) t

theorem two_reach {x y : Two.Pos} (h : Reach Two x y) :
    ((show Nat from y.1) = (show Nat from x.1) ∨ (show Nat from y.1) + 2 ≤ (show Nat from x.1)) ∧
    ((show Nat from y.2) = (show Nat from x.2) ∨ (show Nat from y.2) + 2 ≤ (show Nat from x.2)) := by
  induction h with
  | stay => exact ⟨.inl rfl, .inl rfl⟩
  | step m _ ih =>
    rename_i x y z _
    obtain ⟨(x1 : Nat), (x2 : Nat)⟩ := x
    obtain ⟨(y1 : Nat), (y2 : Nat)⟩ := y
    obtain ⟨(z1 : Nat), (z2 : Nat)⟩ := z
    have m' : (y1 + 2 ≤ x1 ∧ y2 = x2) ∨ (y2 + 2 ≤ x2 ∧ y1 = x1) := m
    have ih' : (z1 = y1 ∨ z1 + 2 ≤ y1) ∧ (z2 = y2 ∨ z2 + 2 ≤ y2) := ih
    exact (show (z1 = x1 ∨ z1 + 2 ≤ x1) ∧ (z2 = x2 ∨ z2 + 2 ≤ x2) by omega)

/-- **"Either" is "both" one rung up.** If kinds `a` and `b` give kind `c` when both have to be
solved, then `a + 1` and `b + 1` give `c + 1` when one of them is enough. -/
theorem either_is_both_shifted {a b c : Nat} (h : SameStretched Two (a, b) ladder c) :
    SameStretched One (a + 1, b + 1) ladder (c + 1) := by
  obtain ⟨R, f, r⟩ := h
  let R' : Nat × Nat → Nat → Prop := fun x n => ((x.1 = 0 ∨ x.2 = 0) ∧ n = 0) ∨
    ∃ a b c : Nat, x = (a + 1, b + 1) ∧ n = c + 1 ∧ R (a, b) c
  refine ⟨R', ?_, .inr ⟨a, b, c, rfl, rfl, r⟩⟩
  rintro (x : Nat × Nat) (n : Nat) (⟨g, rfl⟩ | ⟨a, b, c, rfl, rfl, r⟩)
  · exact ⟨iff_of_true g rfl, fun y m => absurd g m.1,
      fun (k : Nat) (m : k + 2 ≤ 0) => absurd m (by omega)⟩
  · obtain ⟨g, go, back⟩ := f _ _ r
    have g' : a = 0 ∧ b = 0 ↔ c = 0 := g
    have open' : ¬ One.goal ((a + 1 : Nat), (b + 1 : Nat)) := fun h =>
      h.elim (fun h => absurd (show a + 1 = 0 from h) (by omega))
        (fun h => absurd (show b + 1 = 0 from h) (by omega))
    refine ⟨iff_of_false open' (fun h => absurd (show c + 1 = 0 from h) (by omega)), ?_, ?_⟩
    · rintro ⟨(x : Nat), (y : Nat)⟩ m
      have m' : (x + 2 ≤ a + 1 ∧ y = b + 1) ∨ (y + 2 ≤ b + 1 ∧ x = a + 1) := m.2
      by_cases z : x = 0 ∨ y = 0
      · exact ⟨(0 : Nat), .one (show 0 + 2 ≤ c + 1 by omega), .inl ⟨z, rfl⟩⟩
      · obtain ⟨(c' : Nat), rc, r'⟩ := go ((x - 1 : Nat), (y - 1 : Nat))
          (show (x - 1 + 2 ≤ a ∧ y - 1 = b) ∨ (y - 1 + 2 ≤ b ∧ x - 1 = a) by omega)
        have l := ladder_reach rc
        refine ⟨(c' + 1 : Nat), down (by omega), .inr ⟨x - 1, y - 1, c', ?_, rfl, r'⟩⟩
        show (x, y) = (x - 1 + 1, y - 1 + 1)
        rw [show x - 1 + 1 = x by omega, show y - 1 + 1 = y by omega]
    · intro (k : Nat) (m : k + 2 ≤ c + 1)
      by_cases z : k = 0
      · subst z
        have far : ¬ (a = 0 ∧ b = 0) := fun h => absurd (g'.1 h) (by omega)
        by_cases ha : a = 0
        · exact ⟨((a + 1 : Nat), (0 : Nat)), .one (P := One)
            ⟨open', .inr ⟨show 0 + 2 ≤ b + 1 by omega, rfl⟩⟩, .inl ⟨.inr rfl, rfl⟩⟩
        · exact ⟨((0 : Nat), (b + 1 : Nat)), .one (P := One)
            ⟨open', .inl ⟨show 0 + 2 ≤ a + 1 by omega, rfl⟩⟩, .inl ⟨.inl rfl, rfl⟩⟩
      · obtain ⟨⟨(x : Nat), (y : Nat)⟩, rx, r'⟩ := back (k - 1 : Nat) (show k - 1 + 2 ≤ c by omega)
        have l : (x = a ∨ x + 2 ≤ a) ∧ (y = b ∨ y + 2 ≤ b) := two_reach rx
        exact ⟨((x + 1 : Nat), (y + 1 : Nat)),
          one_down (by omega) (by omega) (by omega) (by omega),
          .inr ⟨x, y, k - 1, rfl, by omega, r'⟩⟩

/-! ### Two puzzles that imitate each other and still differ -/

/-- Every move of the first puzzle can be answered by one move of the second. -/
def Imitated (P : Puzzle) (p : P.Pos) (Q : Puzzle) (q : Q.Pos) : Prop :=
  ∃ R : P.Pos → Q.Pos → Prop, R p q ∧ ∀ x y, R x y → (P.goal x ↔ Q.goal y) ∧
    ∀ x', P.move x x' → ∃ y', Q.move y y' ∧ R x' y'

/-- From the start 0 one can go to the goal 1 or to the room 2, and from the room to the goal. With
`pit` one can also fall from the start into 3, where play ends. -/
def rooms (pit : Bool) : Puzzle := ⟨Fin 4, fun a b =>
  (a = 0 ∧ (b = 1 ∨ b = 2 ∨ (b = 3 ∧ pit = true))) ∨ (a = 2 ∧ b = 1), fun a => a = 1⟩

/-- **Two-way imitation is weaker than sameness.** With and without the pit the puzzles imitate each
other move by move, solved exactly with solved. Only one of them can be lost. -/
theorem two_ways_not_same :
    Imitated (rooms false) (0 : Fin 4) (rooms true) (0 : Fin 4) ∧
    Imitated (rooms true) (0 : Fin 4) (rooms false) (0 : Fin 4) ∧
    ¬ SameStretched (rooms false) (0 : Fin 4) (rooms true) (0 : Fin 4) := by
  refine ⟨⟨fun x y => x = y, rfl, ?_⟩,
    ⟨fun x y => x = y ∨ ((show Fin 4 from x) = 3 ∧ (show Fin 4 from y) = 2), .inl rfl, ?_⟩,
    fun same => ?_⟩
  · rintro x _ rfl
    refine ⟨Iff.rfl, fun x' m => ⟨x', ?_, rfl⟩⟩
    exact m.imp (fun h => ⟨h.1, h.2.imp id (.imp id fun h => ⟨h.1, rfl⟩)⟩) id
  · rintro (x : Fin 4) (y : Fin 4) (rfl | ⟨rfl, rfl⟩)
    · refine ⟨Iff.rfl, ?_⟩
      rintro (x' : Fin 4) (⟨rfl, rfl | rfl | ⟨rfl, _⟩⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(1 : Fin 4), .inl ⟨rfl, .inl rfl⟩, .inl rfl⟩
      · exact ⟨(2 : Fin 4), .inl ⟨rfl, .inr (.inl rfl)⟩, .inl rfl⟩
      · exact ⟨(2 : Fin 4), .inl ⟨rfl, .inr (.inl rfl)⟩, .inr ⟨rfl, rfl⟩⟩
      · exact ⟨(1 : Fin 4), .inr ⟨rfl, rfl⟩, .inl rfl⟩
    · refine ⟨(by decide : (3 : Fin 4) = 1 ↔ (2 : Fin 4) = 1), ?_⟩
      rintro x' (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · have safe : Kind (rooms false) 2 (0 : Fin 4) := by
      refine (kind_two _).2 ⟨(by decide : ¬ ((0 : Fin 4) = 1)), fun q r => ?_⟩
      have keep : ∀ {x y : (rooms false).Pos}, Reach (rooms false) x y →
          (show Fin 4 from x) ≠ 3 → (show Fin 4 from y) ≠ 3 := by
        intro x y r
        induction r with
        | stay => exact id
        | step m _ ih =>
          intro _
          refine ih fun e => ?_
          rcases m with ⟨_, h | h | h⟩ | ⟨_, h⟩
          · exact absurd (e.symm.trans h) (by decide)
          · exact absurd (e.symm.trans h) (by decide)
          · exact absurd h.2 (by decide)
          · exact absurd (e.symm.trans h) (by decide)
      have n3 := keep r (by decide : ¬ ((0 : Fin 4) = 3))
      have cases4 : ∀ q : Fin 4, q ≠ 3 → q = 1 ∨ q = 0 ∨ q = 2 := by decide
      rcases cases4 q n3 with rfl | rfl | rfl
      · exact ⟨(1 : Fin 4), .stay _, rfl⟩
      · exact ⟨(1 : Fin 4), .one (.inl ⟨rfl, .inl rfl⟩), rfl⟩
      · exact ⟨(1 : Fin 4), .one (.inr ⟨rfl, rfl⟩), rfl⟩
    obtain ⟨_, h⟩ := (kind_two _).1 ((same_kind same 2).1 safe)
    obtain ⟨g, r, e⟩ := h (3 : Fin 4) (.one (.inl ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩))
    cases r with
    | stay => exact absurd (show (3 : Fin 4) = 1 from e) (by decide)
    | step m _ =>
      rcases m with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd (show (3 : Fin 4) = 0 from h) (by decide)
      · exact absurd (show (3 : Fin 4) = 2 from h) (by decide)

/-! ### Fair moves: no finite list of parts -/

/-- Play stops at a goal. -/
def Stops (P : Puzzle) : Prop := ∀ p q, P.goal p → ¬ P.move p q

/-- A puzzle together with its start. -/
abbrev Start := (P : Puzzle) × P.Pos

/-- What can be joined from the parts in a list by the three ways. Parts may be used repeatedly. -/
inductive From (F : List Start) : Start → Prop
  | part {s} : s ∈ F → From F s
  | both {s t} : From F s → From F t → From F ⟨both s.1 t.1, (s.2, t.2)⟩
  | either {s t} : From F s → From F t → From F ⟨either s.1 t.1, (s.2, t.2)⟩
  | andThen {s t} : From F s → From F t → From F ⟨andThen s.1 t.1 t.2, .inl s.2⟩

theorem From.stops {F : List Start} (f : ∀ s ∈ F, Stops s.1) {s : Start} (h : From F s) :
    Stops s.1 := by
  induction h with
  | part m => exact f _ m
  | both _ _ hs ht =>
    rintro x y ⟨g, g'⟩ (⟨m, _⟩ | ⟨m, _⟩)
    · exact hs _ _ g m
    · exact ht _ _ g' m
  | either _ _ _ _ => exact fun x y g m => m.1 g
  | andThen _ _ _ ht =>
    rintro (x | x) (y | y) g m
    · exact m.1 g.1
    · exact ht _ _ g.2 m.2
    · exact m.elim
    · exact ht _ _ g m

/-- The goal is one move away, there is also a wrong move, and after a wrong first move the goal is
never one move away. -/
def Bait (P : Puzzle) (p : P.Pos) : Prop :=
  ¬ P.goal p ∧ (∃ g, P.move p g ∧ P.goal g) ∧ (∃ x, P.move p x ∧ ¬ P.goal x) ∧
    ∀ x, P.move p x → ¬ P.goal x → ∀ y, P.move x y → ¬ P.goal y

theorem Bait.same {P Q : Puzzle} {p q} (h : SameFair P p Q q) (b : Bait P p) : Bait Q q := by
  obtain ⟨R, f, r⟩ := h
  obtain ⟨n, ⟨g, mg, gg⟩, ⟨x, mx, gx⟩, far⟩ := b
  obtain ⟨e, go, back⟩ := f p q r
  refine ⟨fun h => n (e.2 h), ?_, ?_, fun y m ny z m' gz => ?_⟩
  · obtain ⟨g', m, r'⟩ := go g mg
    exact ⟨g', m, (f _ _ r').1.1 gg⟩
  · obtain ⟨x', m, r'⟩ := go x mx
    exact ⟨x', m, fun h => gx ((f _ _ r').1.2 h)⟩
  · obtain ⟨y₀, m₀, r₀⟩ := back y m
    obtain ⟨z₀, m₁, r₁⟩ := (f _ _ r₀).2.2 z m'
    exact far y₀ m₀ (fun h => ny ((f _ _ r₀).1.1 h)) z₀ m₁ ((f _ _ r₁).1.2 gz)

theorem either_swap {P Q : Puzzle} (p : P.Pos) (q : Q.Pos) :
    SameFair (either P Q) (p, q) (either Q P) (q, p) := by
  refine ⟨fun x y => x.1 = y.2 ∧ x.2 = y.1, ?_, rfl, rfl⟩
  rintro ⟨a, b⟩ ⟨_, _⟩ ⟨rfl, rfl⟩
  refine ⟨Or.comm, ?_, ?_⟩
  · rintro ⟨c, d⟩ ⟨n, m⟩
    exact ⟨(d, c), ⟨fun h => n h.symm, m.symm⟩, rfl, rfl⟩
  · rintro ⟨c, d⟩ ⟨n, m⟩
    exact ⟨(d, c), ⟨fun h => n h.symm, m.symm⟩, rfl, rfl⟩

/-- In "either", if the first part can be solved at once and the whole is a bait, the second part
has no moves and can be left out. -/
theorem either_bait {P Q : Puzzle} (sp : Stops P) {p : P.Pos} {q : Q.Pos}
    (b : Bait (either P Q) (p, q)) (g : P.Pos) (mg : P.move p g) (gg : P.goal g) :
    SameFair (either P Q) (p, q) P p := by
  obtain ⟨n, _, ⟨⟨x1, x2⟩, mx, nx⟩, far⟩ := b
  have wrong : ∀ q', Q.move q q' → Q.goal q' := fun q' m => Classical.byContradiction fun nq =>
    far (p, q') ⟨n, .inr ⟨m, rfl⟩⟩ (fun h => h.elim (fun h => n (.inl h)) nq) (g, q')
      ⟨fun h => h.elim (fun h => n (.inl h)) nq, .inl ⟨mg, rfl⟩⟩ (.inl gg)
  have still : ∀ q', ¬ Q.move q q' := by
    intro q' m
    have gq := wrong q' m
    rcases mx.2 with ⟨_, e⟩ | ⟨m', _⟩
    · have e' : x2 = q := e
      subst e'
      exact far (x1, x2) mx nx (x1, q') ⟨nx, .inr ⟨m, rfl⟩⟩ (.inr gq)
    · exact nx (.inr (wrong _ m'))
  refine ⟨fun x y => x.1 = y ∧ x.2 = q, ?_, rfl, rfl⟩
  rintro ⟨a, _⟩ _ ⟨rfl, rfl⟩
  refine ⟨⟨fun h => h.elim id fun h => absurd (.inr h) n, .inl⟩, ?_, fun a' m => ?_⟩
  · rintro ⟨c, d⟩ ⟨_, ⟨m, e⟩ | ⟨m, _⟩⟩
    · exact ⟨c, m, rfl, e⟩
    · exact absurd m (still _)
  · exact ⟨(a', _), ⟨fun h => h.elim (fun h => sp _ _ h m) fun h => n (.inr h), .inl ⟨m, rfl⟩⟩,
      rfl, rfl⟩

/-- **A bait cannot be joined from other puzzles.** Whatever is put together, a bait is fairly the
same as one of the parts. -/
theorem bait_is_part {F : List Start} (f : ∀ s ∈ F, Stops s.1) {s : Start} (h : From F s) :
    Bait s.1 s.2 → ∃ t ∈ F, SameFair s.1 s.2 t.1 t.2 := by
  induction h with
  | @part s m =>
    intro _
    refine ⟨s, m, fun x y => x = y, ?_, rfl⟩
    rintro x _ rfl
    exact ⟨Iff.rfl, fun x' m => ⟨x', m, rfl⟩, fun x' m => ⟨x', m, rfl⟩⟩
  | @both s t hs ht is it =>
    intro b
    have pass : ∀ {u : Start}, SameFair (both s.1 t.1) (s.2, t.2) u.1 u.2 →
        (Bait u.1 u.2 → ∃ t ∈ F, SameFair u.1 u.2 t.1 t.2) →
        ∃ v ∈ F, SameFair (both s.1 t.1) (s.2, t.2) v.1 v.2 := fun e i => by
      obtain ⟨v, m, k⟩ := i (b.same e)
      exact ⟨v, m, e.trans k⟩
    obtain ⟨⟨g1, g2⟩, m, ⟨h1, h2⟩⟩ := b.2.1
    rcases m with ⟨_, e⟩ | ⟨_, e⟩
    · have g : t.1.goal t.2 := (show g2 = t.2 from e) ▸ h2
      refine pass (u := s) ⟨fun x y => x.1 = y ∧ x.2 = t.2, ?_, rfl, rfl⟩ is
      rintro ⟨a, c⟩ _ ⟨rfl, hc⟩
      have hc' : c = t.2 := hc
      subst hc'
      refine ⟨⟨And.left, fun h => ⟨h, g⟩⟩, ?_, fun a' m => ⟨(a', t.2), .inl ⟨m, rfl⟩, rfl, rfl⟩⟩
      rintro ⟨a', c'⟩ (⟨m, e⟩ | ⟨m, _⟩)
      · exact ⟨a', m, rfl, e⟩
      · exact absurd m (ht.stops f _ _ g)
    · have g : s.1.goal s.2 := (show g1 = s.2 from e) ▸ h1
      refine pass (u := t) ⟨fun x y => x.2 = y ∧ x.1 = s.2, ?_, rfl, rfl⟩ it
      rintro ⟨a, c⟩ _ ⟨rfl, ha⟩
      have ha' : a = s.2 := ha
      subst ha'
      refine ⟨⟨And.right, fun h => ⟨g, h⟩⟩, ?_, fun c' m => ⟨(s.2, c'), .inr ⟨m, rfl⟩, rfl, rfl⟩⟩
      rintro ⟨a', c'⟩ (⟨m, _⟩ | ⟨m, e⟩)
      · exact absurd m (hs.stops f _ _ g)
      · exact ⟨c', m, rfl, e⟩
  | @either s t hs ht is it =>
    intro b
    obtain ⟨⟨g1, g2⟩, m, h⟩ := b.2.1
    rcases m.2 with ⟨m1, e⟩ | ⟨m2, e⟩
    · have hg : s.1.goal g1 := h.elim id fun h =>
        absurd (.inr ((show g2 = t.2 from e) ▸ h)) b.1
      have k := either_bait (hs.stops f) b g1 m1 hg
      obtain ⟨v, mv, kv⟩ := is (b.same k)
      exact ⟨v, mv, k.trans kv⟩
    · have hg : t.1.goal g2 := h.elim (fun h => absurd (.inl ((show g1 = s.2 from e) ▸ h)) b.1) id
      have sw := either_swap s.2 t.2
      have k := sw.trans (either_bait (ht.stops f) (b.same sw) g2 m2 hg)
      obtain ⟨v, mv, kv⟩ := it (b.same k)
      exact ⟨v, mv, k.trans kv⟩
  | @andThen s t hs ht is it =>
    intro b
    by_cases g : s.1.goal s.2
    · have k : SameFair (andThen s.1 t.1 t.2) (.inl s.2) t.1 t.2 := by
        refine ⟨Second s.1 t.1 t.2, ?_, g, rfl⟩
        rintro (x | x) y h
        · obtain ⟨gx, rfl⟩ := h
          refine ⟨⟨And.right, fun h => ⟨gx, h⟩⟩, ?_, fun y' m => ⟨.inr y', ⟨gx, m⟩, rfl⟩⟩
          rintro (x' | y') m
          · exact absurd gx m.1
          · exact ⟨y', m.2, rfl⟩
        · have e : y = x := h
          subst e
          refine ⟨Iff.rfl, ?_, fun y' m => ⟨.inr y', m, rfl⟩⟩
          rintro (x' | y') m
          · exact m.elim
          · exact ⟨y', m, rfl⟩
      obtain ⟨v, mv, kv⟩ := it (b.same k)
      exact ⟨v, mv, k.trans kv⟩
    · have gt : t.1.goal t.2 := by
        obtain ⟨x | y, m, h⟩ := b.2.1
        · exact h.2
        · exact absurd m.1 g
      have k : SameFair (andThen s.1 t.1 t.2) (.inl s.2) s.1 s.2 := by
        refine ⟨fun u x => u = .inl x, ?_, rfl⟩
        rintro _ x rfl
        refine ⟨⟨And.left, fun h => ⟨h, gt⟩⟩, ?_, fun x' m => ⟨.inl x', ⟨?_, m⟩, rfl⟩⟩
        · rintro (x' | y') m
          · exact ⟨x', m.2, rfl⟩
          · exact absurd m.2 (ht.stops f _ _ gt)
        · exact fun h => hs.stops f _ _ h m
      obtain ⟨v, mv, kv⟩ := is (b.same k)
      exact ⟨v, mv, k.trans kv⟩

/-- A straight hall with rooms 0 to `n + 2`. The start is room 1, the exit is room 0, and all other
steps can be undone. The exit is one move away, and everything else is a detour. -/
def hall (n : Nat) : Puzzle := ⟨Fin (n + 3),
  fun i j => i.val ≠ 0 ∧ (j.val + 1 = i.val ∨ j.val = i.val + 1), fun i => i.val = 0⟩

def door (n : Nat) : (hall n).Pos := (⟨1, by omega⟩ : Fin (n + 3))

theorem hall_stops (n : Nat) : Stops (hall n) := fun _ _ g m => m.1 g

/-- Before the exit every step of the hall can be undone. -/
theorem hall_undoable (n : Nat) (p q : (hall n).Pos) (m : (hall n).move p q)
    (g : ¬ (hall n).goal q) : (hall n).move q p := ⟨g, m.2.elim (fun h => .inr h.symm) fun h => .inl h.symm⟩

theorem hall_bait (n : Nat) : Bait (hall n) (door n) := by
  refine ⟨fun h => absurd (show 1 = 0 from h) (by omega),
    ⟨(⟨0, by omega⟩ : Fin (n + 3)), ⟨show 1 ≠ 0 by omega, .inl rfl⟩, rfl⟩,
    ⟨(⟨2, by omega⟩ : Fin (n + 3)), ⟨show 1 ≠ 0 by omega, .inr rfl⟩,
      fun h => absurd (show 2 = 0 from h) (by omega)⟩, ?_⟩
  rintro ⟨x, hx⟩ ⟨_, m⟩ nx ⟨y, hy⟩ ⟨_, m'⟩ gy
  have m1 : x + 1 = 1 ∨ x = 1 + 1 := m
  have nx' : x ≠ 0 := nx
  have m2 : y + 1 = x ∨ y = x + 1 := m'
  have gy' : y = 0 := gy
  omega

/-- A fair matching of two halls keeps the distance to the exit. -/
theorem hall_level {m n : Nat} {R : (hall m).Pos → (hall n).Pos → Prop} (f : Fair (hall m) (hall n) R)
    (k : Nat) : ∀ (i : Fin (m + 3)) (j : Fin (n + 3)), R i j →
      (i.val = k → j.val = k) ∧ (j.val = k → i.val = k) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i j r
    have e : i.val = 0 ↔ j.val = 0 := (f i j r).1
    by_cases z : k = 0
    · omega
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro hk
      by_cases low : j.val < k
      · have := (ih j.val low i j r).2 rfl
        omega
      · obtain ⟨(j' : Fin (n + 3)), ⟨_, mj⟩, r'⟩ := (f i j r).2.1 (⟨k - 1, by omega⟩ : Fin (m + 3))
          ⟨fun h => z (hk.symm.trans h), .inl (show k - 1 + 1 = i.val by omega)⟩
        have mj' : j'.val + 1 = j.val ∨ j'.val = j.val + 1 := mj
        have := (ih (k - 1) (by omega) _ j' r').1 rfl
        omega
    · intro hk
      by_cases low : i.val < k
      · have := (ih i.val low i j r).1 rfl
        omega
      · obtain ⟨(i' : Fin (m + 3)), ⟨_, mi⟩, r'⟩ := (f i j r).2.2 (⟨k - 1, by omega⟩ : Fin (n + 3))
          ⟨fun h => z (hk.symm.trans h), .inl (show k - 1 + 1 = j.val by omega)⟩
        have mi' : i'.val + 1 = i.val ∨ i'.val = i.val + 1 := mi
        have := (ih (k - 1) (by omega) i' _ r').2 rfl
        omega

theorem hall_finite (n : Nat) : Finite (hall n) := by
  refine ⟨(List.range (n + 3)).filterMap fun i => if h : i < n + 3 then
    some (⟨i, h⟩ : Fin (n + 3)) else none, fun (p : Fin (n + 3)) => ?_⟩
  refine List.mem_filterMap.2 ⟨p.val, List.mem_range.2 p.isLt, ?_⟩
  rw [dif_pos p.isLt]

/-- Halls of different length are different under fair moves. -/
theorem halls_differ {m n : Nat} (h : SameFair (hall m) (door m) (hall n) (door n)) : m = n := by
  have no : ∀ {m n : Nat}, SameFair (hall m) (door m) (hall n) (door n) → ¬ m < n := by
    intro m n h l
    obtain ⟨R, f, r⟩ := h
    have climb : ∀ k : Nat, k ≤ m + 1 →
        ∃ (i : Fin (m + 3)) (j : Fin (n + 3)), i.val = k + 1 ∧ j.val = k + 1 ∧ R i j := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨_, _, rfl, rfl, r⟩
      | succ k ih =>
        intro hk
        obtain ⟨i, j, hi, hj, rij⟩ := ih (by omega)
        obtain ⟨(i' : Fin (m + 3)), _, r'⟩ := (f i j rij).2.2 (⟨k + 2, by omega⟩ : Fin (n + 3))
          ⟨fun h => absurd (hj.symm.trans h) (by omega), .inr (show k + 2 = j.val + 1 by omega)⟩
        exact ⟨i', ⟨k + 2, by omega⟩, (hall_level f (k + 2) i' _ r').2 rfl, rfl, r'⟩
    obtain ⟨i, j, hi, hj, rij⟩ := climb (m + 1) (Nat.le_refl _)
    obtain ⟨(i' : Fin (m + 3)), _, r'⟩ := (f i j rij).2.2 (⟨m + 3, by omega⟩ : Fin (n + 3))
      ⟨fun h => absurd (hj.symm.trans h) (by omega), .inr (show m + 3 = j.val + 1 by omega)⟩
    have := (hall_level f (m + 3) i' _ r').2 rfl
    have := i'.isLt
    omega
  have := no h
  have := no h.symm
  omega

/-- From some length on, no hall is fairly the same as a member of a given list. -/
theorem halls_escape (F : List Start) :
    ∃ N, ∀ n, N ≤ n → ∀ t ∈ F, ¬ SameFair t.1 t.2 (hall n) (door n) := by
  induction F with
  | nil => exact ⟨0, fun _ _ _ h => nomatch h⟩
  | cons a F ih =>
    obtain ⟨N, h⟩ := ih
    by_cases hit : ∃ n, SameFair a.1 a.2 (hall n) (door n)
    · obtain ⟨n₀, e⟩ := hit
      refine ⟨N + n₀ + 1, fun n l t m k => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · have := halls_differ (e.symm.trans k)
        omega
      · exact h n (by omega) t m k
    · refine ⟨N, fun n l t m k => ?_⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact hit ⟨n, k⟩
      · exact h n l t m k

/-- **No finite list of parts under fair moves.** For every finite list of puzzles whose play stops
at the goal there is a hall that cannot be joined from them by "both", "either" and "first this,
then that", however often each part is used. A hall is finite, its shortest solution is one move,
and every step before the exit can be undone. -/
theorem no_finite_list (F : List Start) (f : ∀ s ∈ F, Stops s.1) :
    ∃ n, ∀ s, From F s → ¬ SameFair s.1 s.2 (hall n) (door n) := by
  obtain ⟨N, h⟩ := halls_escape F
  refine ⟨N, fun s j e => ?_⟩
  obtain ⟨t, m, k⟩ := bait_is_part f j ((hall_bait N).same e.symm)
  exact h N (Nat.le_refl _) t m (k.symm.trans e)

/-- All halls have the same kind, so the whole infinite list collapses when moves may be stretched. -/
theorem halls_same (m n : Nat) : SameStretched (hall m) (door m) (hall n) (door n) := by
  have two : ∀ n, Kind (hall n) 2 (door n) := by
    intro n
    have out : ∀ k : Nat, ∀ i : Fin (n + 3), i.val = k →
        ∃ g, Reach (hall n) i g ∧ (hall n).goal g := by
      intro k
      induction k with
      | zero => exact fun i h => ⟨i, .stay _, h⟩
      | succ k ih =>
        intro i h
        obtain ⟨g, r, e⟩ := ih ⟨k, by omega⟩ rfl
        exact ⟨g, .step (P := hall n) ⟨show i.val ≠ 0 by omega, .inl h.symm⟩ r, e⟩
    exact (kind_two _).2 ⟨fun h => absurd (show 1 = 0 from h) (by omega),
      fun q _ => out (show Fin (n + 3) from q).val q rfl⟩
  have s : ∀ n, Stays (hall n) := fun n p q g m => absurd m (hall_stops n p q g)
  exact same_of_kind (s m) (s n) (two m) (two n)

end FairMoves

#print axioms FairMoves.kind_decides
#print axioms FairMoves.kinds_differ
#print axioms FairMoves.kind_le_size
#print axioms FairMoves.reversible_one
#print axioms FairMoves.two_raw_parts
#print axioms FairMoves.only_walks
#print axioms FairMoves.only_traps
#print axioms FairMoves.rows_of_four
#print axioms FairMoves.both_rows
#print axioms FairMoves.either_is_both_shifted
#print axioms FairMoves.two_ways_not_same
#print axioms FairMoves.no_finite_list
#print axioms FairMoves.halls_same
