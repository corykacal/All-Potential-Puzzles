-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
# Searching from the start, from the goal, or from both ends

A black-box model of solving. The player knows the whole puzzle except one
hidden fact (which dead end is not a dead end). A *look* at a position shows
whether it is the hidden one. A look is legal only at a position whose
prerequisite has already been looked at: in forward search a position becomes
visible only as a successor of a position already looked at, and in backward
search only as a predecessor.

Main results.
* `needle_lower`: every legal player that finds every candidate within `K`
  looks has `K` at least the number of positions that lie above some candidate.
* `exact_cost`: the oblivious player that looks at that set in order meets the
  bound exactly.
* `tree_cost`: a one-way binary tree of wrong turns with `n` levels below the
  start costs exactly `2^(n+1) - 1` looks from its root. Backward search from the
  goal of the same puzzle follows one chain of `n + 1` looks, and reversing all
  moves exchanges the two numbers.
* `stem_cost`: a chain of `n + 1` forced moves followed by such a tree costs
  exactly `2^(n+1) + n` looks.
* `path_lower`: whatever mixture of forward and backward looks is used, a
  solution path with `e` moves through distinct positions needs at least `e`
  looks. Two-ended search on the stem-and-tree puzzle meets it with `2n + 2`.

Written proofs and the physical reading are in
research/universal/solving_methods.md.
-/

namespace NeedleSearch

/-! ## Part 1. A hidden needle with prerequisites -/

section Needle

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

/-- A player picks the next position to look at from what it has seen. -/
def Player (α : Type) := List (α × Bool) → α

/-- The record after `k` looks when the hidden position is `nd`.
`none` is the member of the family in which no position is special. -/
def run (P : Player α) (nd : Option α) : Nat → List (α × Bool)
  | 0 => []
  | k + 1 => run P nd k ++ [(P (run P nd k), decide (some (P (run P nd k)) = nd))]

/-- The positions looked at. -/
def seen (h : List (α × Bool)) : List α := h.map Prod.fst

theorem length_run (P : Player α) (nd : Option α) : ∀ k, (run P nd k).length = k
  | 0 => rfl
  | k + 1 => by simp [run, length_run P nd k]

theorem seen_succ (P : Player α) (nd : Option α) (k : Nat) :
    seen (run P nd (k + 1)) = seen (run P nd k) ++ [P (run P nd k)] := by
  simp [seen, run]

/-- Each look is at a position with no prerequisite or whose prerequisite has
already been looked at, whatever the hidden position is. -/
def Legal (req : α → Option α) (P : Player α) : Prop :=
  ∀ nd k p, req (P (run P nd k)) = some p → p ∈ seen (run P nd k)

/-- Until the player looks at the hidden position, its record is the record of
the family member with no hidden position. -/
theorem run_blank (P : Player α) (l : α) :
    ∀ k, l ∉ seen (run P none k) → run P (some l) k = run P none k
  | 0, _ => rfl
  | k + 1, h => by
    rw [seen_succ] at h
    have h1 : l ∉ seen (run P none k) := fun m => h (List.mem_append.2 (Or.inl m))
    have h2 : P (run P none k) ≠ l := fun e => h (List.mem_append.2 (Or.inr (by simp [e])))
    have ih := run_blank P l k h1
    show run P (some l) k ++ [(P (run P (some l) k), decide (some (P (run P (some l) k)) = some l))]
      = run P none k ++ [(P (run P none k), decide (some (P (run P none k)) = none))]
    rw [ih]
    simp [h2]

theorem blank_covers (P : Player α) (l : α) (K : Nat)
    (h : l ∈ seen (run P (some l) K)) : l ∈ seen (run P none K) := by
  apply Classical.byContradiction
  intro hn
  rw [run_blank P l K hn] at h
  exact hn h

theorem seen_mono (P : Player α) (nd : Option α) (k : Nat) :
    ∀ d, ∀ x, x ∈ seen (run P nd k) → x ∈ seen (run P nd (k + d))
  | 0, _, h => h
  | d + 1, x, h => by
    rw [← Nat.add_assoc, seen_succ]
    exact List.mem_append.2 (Or.inl (seen_mono P nd k d x h))

theorem blank_closed (req : α → Option α) (P : Player α) (hL : Legal req P) :
    ∀ K y, y ∈ seen (run P none K) → ∀ p, req y = some p → p ∈ seen (run P none K)
  | 0, _, h, _, _ => by simp [seen, run] at h
  | K + 1, y, h, p, hp => by
    rw [seen_succ] at h ⊢
    rcases List.mem_append.1 h with h | h
    · exact List.mem_append.2 (Or.inl (blank_closed req P hL K y h p hp))
    · have e : y = P (run P none K) := by simpa using h
      subst e
      exact List.mem_append.2 (Or.inl (hL none K p hp))

/-- `Above req x y`: `x` is `y` or a prerequisite of a prerequisite ... of `y`. -/
inductive Above (req : α → Option α) : α → α → Prop
  | refl (x : α) : Above req x x
  | up {x y p : α} : req y = some p → Above req x p → Above req x y

theorem Above.trans {req : α → Option α} {x y z : α} (h1 : Above req x y)
    (h2 : Above req y z) : Above req x z := by
  induction h2 with
  | refl => exact h1
  | up hp _ ih => exact Above.up hp ih

theorem closed_above (req : α → Option α) (S : List α)
    (hS : ∀ y, y ∈ S → ∀ p, req y = some p → p ∈ S) {x y : α}
    (h : Above req x y) (hy : y ∈ S) : x ∈ S := by
  induction h with
  | refl => exact hy
  | up hp _ ih => exact ih (hS _ hy _ hp)

/-- A list without repeats inside another list is no longer than it. -/
theorem length_le_of_subset : ∀ (L M : List α), L.Nodup → (∀ x ∈ L, x ∈ M) →
    L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | a :: L, M, hN, hS => by
    have hN' := List.nodup_cons.1 hN
    have ha : a ∈ M := hS a (List.mem_cons_self a L)
    have hsub : ∀ x ∈ L, x ∈ M.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hN'.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hS x (List.mem_cons_of_mem a hx))
    have ih := length_le_of_subset L (M.erase a) hN'.2 hsub
    rw [List.length_erase_of_mem ha] at ih
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

/-- **Lower bound.** If a legal player finds every candidate within `K` looks,
then `K` is at least the size of any list without repeats of positions that lie
above some candidate. -/
theorem needle_lower (req : α → Option α) (P : Player α) (hL : Legal req P)
    (C : List α) (K : Nat) (hP : ∀ l ∈ C, l ∈ seen (run P (some l) K))
    (N : List α) (hN : N.Nodup) (hA : ∀ x ∈ N, ∃ l ∈ C, Above req x l) :
    N.length ≤ K := by
  have hsub : ∀ x ∈ N, x ∈ seen (run P none K) := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := hA x hx
    exact closed_above req _ (blank_closed req P hL K) hxl
      (blank_covers P l K (hP l hl))
  have := length_le_of_subset N _ hN hsub
  simpa [seen, length_run] using this

/-- The player that looks at a fixed list in order, then at `d`. -/
def listPlayer (L : List α) (d : α) : Player α := fun h => L.getD h.length d

theorem seen_listPlayer (L : List α) (d : α) (nd : Option α) :
    ∀ k, k ≤ L.length → seen (run (listPlayer L d) nd k) = L.take k
  | 0, _ => by simp [seen, run]
  | k + 1, hk => by
    rw [seen_succ, seen_listPlayer L d nd k (by omega)]
    have hlt : k < L.length := by omega
    simp only [listPlayer, length_run, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [List.take_succ, List.getElem?_eq_getElem hlt]
    rfl

/-- Every position of the list comes after its prerequisite. -/
def Ordered (req : α → Option α) (L : List α) : Prop :=
  ∀ i (hi : i < L.length) p, req L[i] = some p → p ∈ L.take i

theorem listPlayer_legal (req : α → Option α) (L : List α) (d : α)
    (hO : Ordered req L) (hd : req d = none) : Legal req (listPlayer L d) := by
  intro nd k p hp
  by_cases hk : k < L.length
  · rw [seen_listPlayer L d nd k (Nat.le_of_lt hk)]
    simp only [listPlayer, length_run, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some] at hp
    exact hO k hk p hp
  · simp only [listPlayer, length_run, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hk), Option.getD_none] at hp
    rw [hd] at hp
    exact absurd hp (by simp)

/-- The family member with hidden position `l` is solved within `K` looks. -/
def Solves (req : α → Option α) (C : List α) (K : Nat) : Prop :=
  ∃ P : Player α, Legal req P ∧ ∀ l ∈ C, l ∈ seen (run P (some l) K)

/-- **Exact cost.** If `L` lists without repeats, prerequisites first, exactly
the positions above some candidate, then `L.length` looks suffice and no legal
player manages with fewer. -/
theorem exact_cost (req : α → Option α) (C L : List α) (d : α)
    (hN : L.Nodup) (hO : Ordered req L) (hd : req d = none)
    (hC : ∀ l ∈ C, l ∈ L) (hA : ∀ x ∈ L, ∃ l ∈ C, Above req x l) :
    Solves req C L.length ∧ ∀ K, Solves req C K → L.length ≤ K := by
  refine ⟨⟨listPlayer L d, listPlayer_legal req L d hO hd, ?_⟩, ?_⟩
  · intro l hl
    rw [seen_listPlayer L d (some l) L.length (Nat.le_refl _), List.take_length]
    exact hC l hl
  · rintro K ⟨P, hL, hP⟩
    exact needle_lower req P hL C K hP L hN hA

theorem ordered_append (req : α → Option α) (A B : List α) (hA : Ordered req A)
    (hB : ∀ i (hi : i < B.length) p, req B[i] = some p → p ∈ A ∨ p ∈ B.take i) :
    Ordered req (A ++ B) := by
  intro i hi p hp
  by_cases h : i < A.length
  · rw [List.getElem_append_left A B h] at hp
    rw [List.take_append_of_le_length (Nat.le_of_lt h)]
    exact hA i h p hp
  · have hi' : i - A.length < B.length := by
      simp only [List.length_append] at hi; omega
    have e : (A ++ B)[i] = B[i - A.length]'hi' := List.getElem_append_right A B h
    rw [e] at hp
    rw [List.take_append_eq_append_take, List.take_of_length_le (by omega)]
    rcases hB _ hi' p hp with hp | hp
    · exact List.mem_append.2 (Or.inl hp)
    · exact List.mem_append.2 (Or.inr hp)

end Needle

/-! ## Part 2. A one-way tree of wrong turns

A position of the tree is the list of turns taken from the root, last turn
first. The prerequisite of a position is the position one turn earlier: in
forward search the children of a position appear only when it is looked at.
-/

section Tree

/-- All positions `n` turns below the root. -/
def level : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (level k).map (List.cons false) ++ (level k).map (List.cons true)

theorem mem_level : ∀ k (v : List Bool), v ∈ level k ↔ v.length = k
  | 0, v => by cases v <;> simp [level]
  | k + 1, v => by
    cases v with
    | nil => simp [level]
    | cons b w =>
      cases b <;> simp [level, mem_level k w]

theorem length_level : ∀ k, (level k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp [level, length_level k, Nat.pow_succ]; omega

theorem nodup_level : ∀ k, (level k).Nodup
  | 0 => by simp [level, List.Nodup]
  | k + 1 => by
    have ih := nodup_level k
    unfold List.Nodup at ih ⊢
    simp only [level]
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h e => h (List.cons.inj e).2) ih
    · intro a ha b hb e
      simp only [List.mem_map] at ha hb
      obtain ⟨x, _, rfl⟩ := ha
      obtain ⟨y, _, rfl⟩ := hb
      exact Bool.noConfusion (List.cons.inj e).1

/-- All positions of the tree with `n` levels below the root, level by level. -/
def nodes : Nat → List (List Bool)
  | 0 => level 0
  | n + 1 => nodes n ++ level (n + 1)

theorem mem_nodes : ∀ n (v : List Bool), v ∈ nodes n ↔ v.length ≤ n
  | 0, v => by simp [nodes, mem_level]
  | n + 1, v => by
    simp only [nodes, List.mem_append, mem_nodes n v, mem_level]
    omega

theorem length_nodes : ∀ n, (nodes n).length + 1 = 2 ^ (n + 1)
  | 0 => rfl
  | n + 1 => by
    have ih := length_nodes n
    simp only [nodes, List.length_append, length_level, Nat.pow_succ] at ih ⊢
    omega

theorem nodup_nodes : ∀ n, (nodes n).Nodup
  | 0 => nodup_level 0
  | n + 1 => by
    have ih := nodup_nodes n
    unfold List.Nodup at ih ⊢
    simp only [nodes]
    rw [List.pairwise_append]
    refine ⟨ih, nodup_level (n + 1), ?_⟩
    intro a ha b hb e
    rw [mem_nodes] at ha
    rw [mem_level] at hb
    subst e
    omega

/-- The prerequisite of a tree position: the position one turn earlier. -/
def treeReq : List Bool → Option (List Bool)
  | [] => none
  | _ :: w => some w

theorem ordered_nodes : ∀ n, Ordered treeReq (nodes n)
  | 0 => by
    intro i hi p hp
    have h0 : i = 0 := by simp [nodes, level] at hi; omega
    subst h0
    simp [nodes, level, treeReq] at hp
  | n + 1 => by
    apply ordered_append _ _ _ (ordered_nodes n)
    intro i hi p hp
    left
    have hm : (level (n + 1))[i] ∈ level (n + 1) := List.getElem_mem _ _ _
    revert hp hm
    generalize (level (n + 1))[i] = v
    intro hp hm
    rw [mem_level] at hm
    cases v with
    | nil => simp at hm
    | cons b w =>
      simp only [treeReq, Option.some.injEq] at hp
      subst hp
      rw [mem_nodes]
      simp at hm
      omega

theorem above_leaf (v : List Bool) : ∀ m,
    Above treeReq v (List.replicate m false ++ v)
  | 0 => Above.refl v
  | m + 1 => Above.up (p := List.replicate m false ++ v) rfl (above_leaf v m)

theorem nodes_above (n : Nat) : ∀ x ∈ nodes n, ∃ l ∈ level n, Above treeReq x l := by
  intro x hx
  rw [mem_nodes] at hx
  refine ⟨List.replicate (n - x.length) false ++ x, ?_, above_leaf x _⟩
  rw [mem_level]
  simp
  omega

/-- **Forward search in a one-way tree of wrong turns.** The goal hangs below
one unknown position `n` turns below the start. Some legal player always finds
it within `2^(n+1) - 1` looks, and no legal player always finds it with fewer,
even one that knows everything except which position it is. -/
theorem tree_cost (n : Nat) :
    Solves treeReq (level n) (2 ^ (n + 1) - 1) ∧
    ∀ K, Solves treeReq (level n) K → 2 ^ (n + 1) - 1 ≤ K := by
  have e : (nodes n).length = 2 ^ (n + 1) - 1 := by
    have := length_nodes n; omega
  have h := exact_cost treeReq (level n) (nodes n) [] (nodup_nodes n)
    (ordered_nodes n) rfl
    (fun l hl => (mem_nodes n l).2 (by rw [(mem_level n l).1 hl]; exact Nat.le_refl _))
    (nodes_above n)
  rw [e] at h
  exact h

end Tree

/-! ## Part 3. A chain of forced moves, then the tree

The start is followed by `n` forced moves to a position `m` (`inl 0` is the
start, `inl n` is the last position before `m`), and `m = inr []` is the root of
a tree of wrong turns as in Part 2. In the puzzle "stem then tree" searched
from the start, or its reverse searched from the goal, this is the prerequisite
structure.
-/

section Stem

/-- Prerequisites: each chain position needs the one before it, the root of the
tree needs the end of the chain, and each tree position needs its parent. -/
def stemReq (n : Nat) : Sum Nat (List Bool) → Option (Sum Nat (List Bool))
  | .inl 0 => none
  | .inl (i + 1) => some (.inl i)
  | .inr [] => some (.inl n)
  | .inr (_ :: w) => some (.inr w)

/-- The chain `inl 0, ..., inl i`. -/
def chain : Nat → List (Sum Nat (List Bool))
  | 0 => [.inl 0]
  | i + 1 => chain i ++ [.inl (i + 1)]

theorem mem_chain : ∀ i (x : Sum Nat (List Bool)), x ∈ chain i ↔ ∃ j, j ≤ i ∧ x = .inl j
  | 0, x => by
    simp only [chain, List.mem_singleton]
    constructor
    · intro h; exact ⟨0, Nat.le_refl _, h⟩
    · rintro ⟨j, hj, rfl⟩
      have : j = 0 := by omega
      rw [this]
  | i + 1, x => by
    simp only [chain, List.mem_append, mem_chain i, List.mem_singleton]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨i + 1, Nat.le_refl _, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j ≤ i
      · exact Or.inl ⟨j, h, rfl⟩
      · right
        have : j = i + 1 := by omega
        rw [this]

theorem length_chain : ∀ i, (chain i).length = i + 1
  | 0 => rfl
  | i + 1 => by simp [chain, length_chain i]

theorem nodup_chain : ∀ i, (chain i).Nodup
  | 0 => by simp [chain, List.Nodup]
  | i + 1 => by
    have ih := nodup_chain i
    unfold List.Nodup at ih ⊢
    simp only [chain]
    rw [List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb e
    rw [mem_chain] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    simp only [List.mem_singleton] at hb
    subst hb
    simp only [Sum.inl.injEq] at e
    omega

theorem ordered_chain (n : Nat) : ∀ i, Ordered (stemReq n) (chain i)
  | 0 => by
    intro k hk p hp
    have h0 : k = 0 := by simp [chain] at hk; omega
    subst h0
    simp [chain, stemReq] at hp
  | i + 1 => by
    apply ordered_append _ _ _ (ordered_chain n i)
    intro k hk p hp
    left
    have h0 : k = 0 := by simp at hk; omega
    subst h0
    simp only [List.getElem_singleton, stemReq, Option.some.injEq] at hp
    subst hp
    rw [mem_chain]
    exact ⟨i, Nat.le_refl _, rfl⟩

/-- The positions searched: the chain, then the tree. -/
def stemNodes (n : Nat) : List (Sum Nat (List Bool)) :=
  chain n ++ (nodes n).map .inr

theorem length_stemNodes (n : Nat) : (stemNodes n).length = 2 ^ (n + 1) + n := by
  have := length_nodes n
  simp only [stemNodes, List.length_append, length_chain, List.length_map]
  omega

theorem nodup_stemNodes (n : Nat) : (stemNodes n).Nodup := by
  unfold stemNodes List.Nodup
  rw [List.pairwise_append]
  refine ⟨nodup_chain n, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h e => h (Sum.inr.inj e)) (nodup_nodes n)
  · intro a ha b hb e
    rw [mem_chain] at ha
    obtain ⟨j, _, rfl⟩ := ha
    simp only [List.mem_map] at hb
    obtain ⟨y, _, rfl⟩ := hb
    exact Sum.noConfusion e

theorem ordered_stemNodes (n : Nat) : Ordered (stemReq n) (stemNodes n) := by
  apply ordered_append _ _ _ (ordered_chain n n)
  intro i hi p hp
  have hi' : i < (nodes n).length := by simpa using hi
  have e : ((nodes n).map Sum.inr)[i] = Sum.inr (nodes n)[i] := List.getElem_map _
  rw [e] at hp
  have ho := ordered_nodes n i hi'
  revert hp ho
  generalize (nodes n)[i] = v
  intro hp ho
  cases v with
  | nil =>
    simp only [stemReq, Option.some.injEq] at hp
    subst hp
    left
    rw [mem_chain]
    exact ⟨n, Nat.le_refl _, rfl⟩
  | cons b w =>
    simp only [stemReq, Option.some.injEq] at hp
    subst hp
    right
    rw [← List.map_take]
    exact List.mem_map_of_mem _ (ho w rfl)

theorem stem_above_leaf (n : Nat) (v : List Bool) : ∀ m,
    Above (stemReq n) (.inr v) (.inr (List.replicate m false ++ v))
  | 0 => Above.refl _
  | m + 1 => Above.up (p := .inr (List.replicate m false ++ v)) rfl (stem_above_leaf n v m)

theorem chain_above (n j : Nat) : ∀ m, Above (stemReq n) (.inl j) (.inl (j + m))
  | 0 => Above.refl _
  | m + 1 => Above.up (p := .inl (j + m)) rfl (chain_above n j m)

theorem stemNodes_above (n : Nat) :
    ∀ x ∈ stemNodes n, ∃ l ∈ (level n).map .inr, Above (stemReq n) x l := by
  have leaf : List.replicate n false ∈ level n := by rw [mem_level]; simp
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · rw [mem_chain] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨.inr (List.replicate n false), List.mem_map_of_mem _ leaf, ?_⟩
    have h1 : Above (stemReq n) (.inl j) (.inl n) := by
      have := chain_above n j (n - j)
      rwa [show j + (n - j) = n by omega] at this
    have h2 : Above (stemReq n) (.inl n) (.inr []) := Above.up rfl (Above.refl _)
    have h3 := stem_above_leaf n [] n
    rw [List.append_nil] at h3
    exact (h1.trans h2).trans h3
  · simp only [List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_nodes] at hv
    refine ⟨.inr (List.replicate (n - v.length) false ++ v), ?_, stem_above_leaf n v _⟩
    apply List.mem_map_of_mem
    rw [mem_level]
    simp
    omega

/-- **Search from one end through a chain of forced moves and a tree of wrong
turns.** Exactly `2^(n+1) + n` looks are needed and enough. -/
theorem stem_cost (n : Nat) :
    Solves (stemReq n) ((level n).map .inr) (2 ^ (n + 1) + n) ∧
    ∀ K, Solves (stemReq n) ((level n).map .inr) K → 2 ^ (n + 1) + n ≤ K := by
  have h := exact_cost (stemReq n) ((level n).map .inr) (stemNodes n) (.inl 0)
    (nodup_stemNodes n) (ordered_stemNodes n) rfl
    (by
      intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨v, hv, rfl⟩ := hl
      apply List.mem_append.2 (Or.inr _)
      apply List.mem_map_of_mem
      rw [mem_nodes, (mem_level n v).1 hv]
      exact Nat.le_refl _)
    (stemNodes_above n)
  rw [length_stemNodes] at h
  exact h

end Stem

/-! ## Part 4. Any mixture of forward and backward looks

A forward look at `a` shows the moves out of `a`, a backward look at `b` shows
the moves into `b`. A move `a → b` is known once `a` has had a forward look or
`b` a backward look. One look shows at most one move of a path through distinct
positions, so a solution of `e` moves needs at least `e` looks.
-/

section Path

set_option linter.unusedSectionVars false

variable {α : Type} [DecidableEq α]

inductive Dir
  | fwd
  | bwd
  deriving DecidableEq

/-- Every move of the path is known from the looks. -/
def Known (looks : List (α × Dir)) : List α → Prop
  | a :: b :: rest => ((a, Dir.fwd) ∈ looks ∨ (b, Dir.bwd) ∈ looks) ∧ Known looks (b :: rest)
  | _ => True

/-- For each move, a look that shows it. -/
def witness (looks : List (α × Dir)) : List α → List (α × Dir)
  | a :: b :: rest =>
    (if (a, Dir.fwd) ∈ looks then (a, Dir.fwd) else (b, Dir.bwd)) :: witness looks (b :: rest)
  | _ => []

theorem witness_length (looks : List (α × Dir)) : ∀ path : List α,
    (witness looks path).length + 1 ≥ path.length
  | [] => by simp [witness]
  | [_] => by simp [witness]
  | a :: b :: rest => by
    have := witness_length looks (b :: rest)
    simp only [witness, List.length_cons] at this ⊢
    omega

theorem witness_shape (looks : List (α × Dir)) : ∀ (b : α) (rest : List α) (c : α × Dir),
    c ∈ witness looks (b :: rest) →
      (c.2 = Dir.fwd ∧ c.1 ∈ b :: rest) ∨ (c.2 = Dir.bwd ∧ c.1 ∈ rest)
  | _, [], c, h => by simp [witness] at h
  | b, b' :: rest, c, h => by
    simp only [witness, List.mem_cons] at h
    rcases h with h | h
    · by_cases hf : (b, Dir.fwd) ∈ looks
      · simp only [hf, if_true] at h
        subst h
        exact Or.inl ⟨rfl, List.mem_cons_self _ _⟩
      · simp only [hf, if_false] at h
        subst h
        exact Or.inr ⟨rfl, List.mem_cons_self _ _⟩
    · rcases witness_shape looks b' rest c (by simpa [witness] using h) with h | h
      · exact Or.inl ⟨h.1, List.mem_cons_of_mem _ h.2⟩
      · exact Or.inr ⟨h.1, List.mem_cons_of_mem _ h.2⟩

theorem witness_nodup (looks : List (α × Dir)) : ∀ path : List α, path.Nodup →
    (witness looks path).Nodup
  | [], _ => by simp [witness, List.Nodup]
  | [_], _ => by simp [witness, List.Nodup]
  | a :: b :: rest, h => by
    have h1 := List.nodup_cons.1 h
    have h2 := List.nodup_cons.1 h1.2
    have ih := witness_nodup looks (b :: rest) h1.2
    simp only [witness]
    apply List.nodup_cons.2
    refine ⟨?_, by simpa [witness] using ih⟩
    intro hm
    have hm' : (if (a, Dir.fwd) ∈ looks then (a, Dir.fwd) else (b, Dir.bwd)) ∈
        witness looks (b :: rest) := by simpa [witness] using hm
    rcases witness_shape looks b rest _ hm' with ⟨hd, hx⟩ | ⟨hd, hx⟩
    · by_cases hf : (a, Dir.fwd) ∈ looks
      · simp only [hf, if_true] at hx
        exact h1.1 hx
      · simp only [hf, if_false] at hd
        exact Dir.noConfusion hd
    · by_cases hf : (a, Dir.fwd) ∈ looks
      · simp only [hf, if_true] at hd
        exact Dir.noConfusion hd
      · simp only [hf, if_false] at hx
        exact h2.1 hx

theorem witness_sub (looks : List (α × Dir)) : ∀ path : List α, Known looks path →
    ∀ c ∈ witness looks path, c ∈ looks
  | [], _, c, h => by simp [witness] at h
  | [_], _, c, h => by simp [witness] at h
  | a :: b :: rest, hk, c, h => by
    simp only [witness, List.mem_cons] at h
    rcases h with h | h
    · subst h
      by_cases hf : (a, Dir.fwd) ∈ looks
      · simp only [hf, if_true]
      · simp only [hf, if_false]
        exact hk.1.resolve_left hf
    · exact witness_sub looks (b :: rest) hk.2 c (by simpa [witness] using h)

/-- **Lower bound for every mixture of directions.** If the looks show every
move of a path through distinct positions, there are at least as many looks as
moves. -/
theorem path_lower (looks : List (α × Dir)) (path : List α) (hN : path.Nodup)
    (hK : Known looks path) : path.length ≤ looks.length + 1 := by
  have h1 := length_le_of_subset _ looks (witness_nodup looks path hN)
    (witness_sub looks path hK)
  have h2 := witness_length looks path
  omega

/-- One look per move is enough: a forward look at every position of the path
but the last shows every move. -/
theorem forward_known (path : List α) :
    Known ((path.map fun a => (a, Dir.fwd))) path := by
  suffices h : ∀ (pre : List α) (p : List α),
      Known (((pre ++ p).map fun a => (a, Dir.fwd))) p by
    simpa using h [] path
  intro pre p
  induction p generalizing pre with
  | nil => simp [Known]
  | cons a rest ih =>
    cases rest with
    | nil => simp [Known]
    | cons b rest' =>
      refine ⟨Or.inl (by simp), ?_⟩
      have := ih (pre ++ [a])
      simpa using this

end Path

end NeedleSearch

#print axioms NeedleSearch.exact_cost
#print axioms NeedleSearch.tree_cost
