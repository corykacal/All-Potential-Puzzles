-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Prepend `HiddenDefs.lean`.

How many pushes does it take to learn a closed box about which nothing is known but its size?

A box has at most N states and d pushes, and every push can be taken back by another push. The
player feels when a push is blocked. This file proves that one fixed list of pushes, whose length is
a polynomial in N and d, works out every such box. If two boxes give the same answers to the list,
then no later push can ever show a difference between them. The same list serves all boxes, so the
player does not even have to think on the way.

What is proved:

* `feel_learns` and `feel_learns_present`. The list for boxes that can be felt. Its length is
  `budget N d b`, which is 2 N^4 d (2 b N d + N^2 + 2 b + 1), where b is any number with
  N + 1 ≤ 2^b. The player need not know which push takes back which. Different pushes have to be
  taken back by different pushes (`Paired`).
* `side_tight`. The reason: two boxes side by side move reversibly until their answers differ for
  the first time. At most d pushes arrive at each pair of states.
* `one_list_for_all`. The general tool. It turns this count into a list, for any finite family of
  systems with an exit. `wait_le` bounds the mean time to the exit under random pushes by n^2 d for
  n places.
* `one_list_solves`. One list of 2 N^2 d (b N d + N + b + 1) pushes passes through the goal of every
  reversible box with at most N states. Here blocks may be silent.
* `hush_learns_own_inverse`. If every push takes itself back, silence does no harm to learning.
* `silent_list_long` and `silent_learning_long`. In general it does. There are mazes with three
  pushes and at most 8 n + 8 states for which every list that works with silent blocks has at least
  2^n pushes. For a known maze 2 n + 3 pushes are enough (`short_way`), and with feel a single push
  (`one_push_with_feel`).
* `stairs_need`. With one-way moves feeling does not help. On a staircase where a wrong push drops
  you to the bottom, every plan needs at least d^n + n - 1 pushes for n + 1 states in the worst
  case, also if it reacts to all that is felt and seen.

How the proof of the polynomial works. Let n be the number of pairs of states. Suppose that the
mean time to the first difference were larger than n * (n d) from some pair. Then some interval of
length n d below it contains no mean time at all. Look at the pairs above that interval. A pair has
at most d ways in, so any push that leaves this collection makes room for a way in that is not used,
and the sum of the mean times does not balance. So no push leaves the collection, and no difference
can ever be reached. After twice the bound at least half of all lists of pushes have shown the
difference. Hence some list works for half of all pairs of boxes, and we go on with the other half.

What was known. Random walks on undirected graphs and one traversal sequence for all of them:
R. Aleliunas, R. M. Karp, R. J. Lipton, L. Lovasz and C. Rackoff, Random walks, universal traversal
sequences, and the complexity of maze problems, 1979. `one_list_solves` is their theorem in the words
of boxes. J. Czyzowicz, A. Kosowski and A. Pelc, How to meet when you forget, 2012, tell two places
of one network apart in this way. The staircase goes back to E. F. Moore, Gedanken-experiments on
sequential machines, 1956. A player who may react to what is seen can learn silent reversible boxes
with polynomially many pushes, by D. Ron and R. Rubinfeld, Exactly learning automata of small cover
time, 1997. So `silent_learning_long` is about fixed lists only.

What is not covered. The list is shown to exist and is not written down. The bounds are not the best
ones. Boxes in which several pushes share one way back are not covered. Nothing is said about how
long it takes to draw the plan of the box from the answers.
-/

namespace LearnLayout

open HiddenPlay

/-! ### Sums over lists -/

section Sums
variable {α β : Type}

/-- The sum of `f` over a list. -/
def total (f : α → Nat) : List α → Nat
  | [] => 0
  | a :: l => f a + total f l

theorem total_append (f : α → Nat) (l k : List α) : total f (l ++ k) = total f l + total f k := by
  induction l with
  | nil => simp [total]
  | cons a l ih => rw [List.cons_append, total, total, ih]; omega

theorem total_le {f g : α → Nat} {l : List α} (h : ∀ a ∈ l, f a ≤ g a) : total f l ≤ total g l := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a (List.mem_cons_self _ _)
    simp only [total]; omega

theorem total_const (c : Nat) (l : List α) : total (fun _ => c) l = l.length * c := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total, ih, List.length_cons, Nat.succ_mul]; omega

theorem total_add (f g : α → Nat) (l : List α) :
    total (fun a => f a + g a) l = total f l + total g l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [total, ih]; omega

theorem total_mul (c : Nat) (f : α → Nat) (l : List α) : total (fun a => c * f a) l = c * total f l := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [total, ih, Nat.mul_add]

theorem total_map (f : β → Nat) (g : α → β) (l : List α) :
    total f (l.map g) = total (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, total, ih]

theorem total_comm (f : α → β → Nat) (l : List α) (k : List β) :
    total (fun a => total (f a) k) l = total (fun b => total (fun a => f a b) l) k := by
  induction l with
  | nil => simp only [total, total_const, Nat.mul_zero]
  | cons a l ih => simp only [total, ih, total_add]

/-- Some entry is at most the average. -/
theorem below_average (f : α → Nat) : ∀ (l : List α), l ≠ [] → ∃ a ∈ l, l.length * f a ≤ total f l
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, by simp [total]⟩
  | a :: b :: l, _ => by
    obtain ⟨c, hc, le⟩ := below_average f (b :: l) (by simp)
    by_cases h : f a ≤ f c
    · refine ⟨a, by simp, ?_⟩
      have : (b :: l).length * f a ≤ (b :: l).length * f c := Nat.mul_le_mul_left _ h
      rw [List.length_cons, Nat.succ_mul, total]; omega
    · refine ⟨c, List.mem_cons_of_mem _ hc, ?_⟩
      rw [List.length_cons, Nat.succ_mul, total]; omega

/-- If `φ` sends different entries of `xs` to different entries of `ys`, and `F` is at least `c` on
`ys`, then the sum over `ys` is larger by at least `c` for every entry that is missed. -/
theorem total_inj (F : β → Nat) (c : Nat) (φ : α → β) : ∀ (xs : List α) (ys : List β), xs.Nodup →
    (∀ a ∈ xs, ∀ b ∈ xs, φ a = φ b → a = b) → (∀ a ∈ xs, φ a ∈ ys) → (∀ b ∈ ys, c ≤ F b) →
    total (fun a => F (φ a)) xs + ys.length * c ≤ total F ys + xs.length * c
  | [], ys, _, _, _, hc => by
    have := total_le (l := ys) (f := fun _ => c) (g := F) hc
    rw [total_const] at this
    simpa [total] using this
  | a :: xs, ys, nd, inj, into, hc => by
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (into a (List.mem_cons_self _ _))
    rw [List.nodup_cons] at nd
    have ih := total_inj F c φ xs (l ++ r) nd.2
      (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (fun b hb => by
        have h := into b (List.mem_cons_of_mem _ hb)
        have ne : φ b ≠ φ a := fun e =>
          nd.1 (inj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self _ _) e ▸ hb)
        simp only [List.mem_append, List.mem_cons] at h ⊢
        rcases h with h | h | h
        · exact Or.inl h
        · exact absurd h ne
        · exact Or.inr h)
      (fun b hb => hc b (by
        simp only [List.mem_append, List.mem_cons] at hb ⊢
        rcases hb with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)))
    have hl : (l ++ φ a :: r).length = (l ++ r).length + 1 := by simp; omega
    have ht : total F (l ++ φ a :: r) = total F (l ++ r) + F (φ a) := by
      simp only [total_append, total]; omega
    rw [hl, ht, List.length_cons, Nat.succ_mul, Nat.succ_mul, total]
    omega

/-- Different entries with different images in `ys`: then `ys` is at least as long. -/
theorem length_inj (φ : α → β) (xs : List α) (ys : List β) (nd : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, φ a = φ b → a = b) (into : ∀ a ∈ xs, φ a ∈ ys) :
    xs.length ≤ ys.length := by
  have := total_inj (fun _ => 1) 0 φ xs ys nd inj into (fun _ _ => Nat.zero_le _)
  rw [total_const, total_const] at this
  omega

end Sums

/-! ### Finite collections -/

/-- `α` has exactly `c` elements. -/
def Listing (α : Type) (c : Nat) : Prop := ∃ l : List α, l.Nodup ∧ l.length = c ∧ ∀ a, a ∈ l

section Listings
variable {α β : Type}

theorem nodup_map {φ : α → β} {l : List α} (nd : l.Nodup) (inj : ∀ a b, φ a = φ b → a = b) :
    (l.map φ).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact nd.imp fun h e => h (inj _ _ e)

theorem nodup_append {l k : List α} (hl : l.Nodup) (hk : k.Nodup) (h : ∀ a ∈ l, a ∉ k) :
    (l ++ k).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_append]
  exact ⟨hl, hk, fun a ha b hb e => h a ha (e ▸ hb)⟩

/-- All pairs. -/
def pairs : List α → List β → List (α × β)
  | [], _ => []
  | a :: l, k => k.map (fun b => (a, b)) ++ pairs l k

theorem mem_pairs {l : List α} {k : List β} {p : α × β} : p ∈ pairs l k ↔ p.1 ∈ l ∧ p.2 ∈ k := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    obtain ⟨x, y⟩ := p
    simp only [pairs, List.mem_append, List.mem_map, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨b, hb, rfl, rfl⟩ | ⟨h, h'⟩)
      · exact ⟨Or.inl rfl, hb⟩
      · exact ⟨Or.inr h, h'⟩
    · rintro ⟨rfl | h, h'⟩
      · exact Or.inl ⟨y, h', rfl, rfl⟩
      · exact Or.inr ⟨h, h'⟩

theorem length_pairs (l : List α) (k : List β) : (pairs l k).length = l.length * k.length := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih => simp only [pairs, List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]; omega

theorem nodup_pairs {l : List α} {k : List β} (hl : l.Nodup) (hk : k.Nodup) : (pairs l k).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    refine nodup_append (nodup_map hk fun b b' e => (Prod.mk.inj e).2) (ih hl.2) ?_
    intro p hp hp'
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hp
    exact hl.1 (mem_pairs.1 hp').1

theorem total_pairs (f : α × β → Nat) (l : List α) (k : List β) :
    total f (pairs l k) = total (fun a => total (fun b => f (a, b)) k) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pairs, total_append, total_map, total, ih]

theorem Listing.prod {a b : Nat} (ha : Listing α a) (hb : Listing β b) : Listing (α × β) (a * b) := by
  obtain ⟨l, nl, rfl, cl⟩ := ha
  obtain ⟨k, nk, rfl, ck⟩ := hb
  exact ⟨pairs l k, nodup_pairs nl nk, length_pairs l k, fun p => mem_pairs.2 ⟨cl _, ck _⟩⟩

theorem Listing.of_inj {a : Nat} (ha : Listing α a) (φ : α → β) (inj : ∀ a b, φ a = φ b → a = b)
    (sur : ∀ b, ∃ a, φ a = b) : Listing β a := by
  obtain ⟨l, nl, rfl, cl⟩ := ha
  refine ⟨l.map φ, nodup_map nl inj, List.length_map _ _, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := sur b
  exact List.mem_map.2 ⟨a, cl a, rfl⟩

theorem Listing.bool : Listing Bool 2 := ⟨[true, false], by decide, rfl, by intro b; cases b <;> simp⟩

theorem Listing.option {a : Nat} (ha : Listing α a) : Listing (Option α) (a + 1) := by
  obtain ⟨l, nl, rfl, cl⟩ := ha
  refine ⟨none :: l.map some, ?_, by simp, ?_⟩
  · rw [List.nodup_cons]
    exact ⟨by simp, nodup_map nl fun _ _ => Option.some.inj⟩
  · intro o
    cases o with
    | none => simp
    | some a => simp [cl a]

theorem Listing.fin : ∀ n : Nat, Listing (Fin n) n
  | 0 => ⟨[], by simp, rfl, fun a => a.elim0⟩
  | n + 1 => by
    obtain ⟨l, nl, hl, cl⟩ := Listing.fin n
    refine ⟨0 :: l.map Fin.succ, ?_, by simp [hl], ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_map nl fun a b e => Fin.succ_inj.1 e⟩
      intro h
      obtain ⟨a, _, ha⟩ := List.mem_map.1 h
      exact absurd ha (Fin.succ_ne_zero a)
    · intro a
      rcases Nat.eq_zero_or_pos a.val with h | h
      · exact List.mem_cons.2 (Or.inl (Fin.ext h))
      · refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨a.val - 1, by omega⟩, cl _, Fin.ext ?_⟩)
        simp only [Fin.succ_mk]; omega

theorem Listing.fun {a : Nat} (ha : Listing α a) : ∀ n : Nat, Listing (Fin n → α) (a ^ n)
  | 0 => ⟨[fun i => i.elim0], by simp, rfl, fun f => by
      rw [List.mem_singleton]; funext i; exact i.elim0⟩
  | n + 1 => by
    have h := (ha.prod (Listing.fun ha n)).of_inj
      (β := Fin (n + 1) → α) (fun p i => if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩) ?_ ?_
    · rw [Nat.pow_succ, Nat.mul_comm]; exact h
    · rintro ⟨x, f⟩ ⟨y, g⟩ e
      have h0 := congrFun e ⟨0, by omega⟩
      simp only [dif_pos] at h0
      refine Prod.ext h0 (funext fun i => ?_)
      have := congrFun e ⟨i.val + 1, by omega⟩
      simpa using this
    · intro f
      refine ⟨(f ⟨0, by omega⟩, fun i => f ⟨i.val + 1, by omega⟩), funext fun i => ?_⟩
      by_cases h : i.val = 0
      · simp only [dif_pos h]; congr 1; exact Fin.ext h.symm
      · simp only [dif_neg h]; congr 1; apply Fin.ext; show i.val - 1 + 1 = i.val; omega

end Listings

/-! ### The engine: one list for a whole family of systems

A system has places `V` and pushes `M`. A push leads to a place or to the exit, which is `none`.
It is *tight* if at most one push in each slot `(place, push)` arrives there, in the sense that the
arrivals at a place can be told apart by a push. Then a place has at most as many ways in as there
are pushes. -/

section Engine
variable {I V M : Type}

/-- Follow a list until the exit. -/
def follow (δ : V → M → Option V) : List M → V → Option V
  | [], v => some v
  | m :: w, v => (δ v m).bind (follow δ w)

theorem follow_append (δ : V → M → Option V) (u w : List M) (v : V) :
    follow δ (u ++ w) v = (follow δ u v).bind (follow δ w) := by
  induction u generalizing v with
  | nil => rfl
  | cons m u ih =>
    show (δ v m).bind (follow δ (u ++ w)) = ((δ v m).bind (follow δ u)).bind (follow δ w)
    cases δ v m with
    | none => rfl
    | some x => exact ih x

def CanExit (δ : V → M → Option V) (v : V) : Prop := ∃ w, follow δ w v = none

/-- Arrivals at the same place are named by different pushes. -/
def Tight (δ : V → M → Option V) : Prop :=
  ∃ slot : V → M → M, ∀ v m v' m' w, δ v m = some w → δ v' m' = some w →
    slot v m = slot v' m' → v = v' ∧ m = m'

/-- A function on places, with value 0 at the exit. -/
def orZero (f : V → Nat) : Option V → Nat
  | none => 0
  | some v => f v

/-- The number of lists of length `L` that have not reached the exit. -/
def late (δ : V → M → Option V) (ms : List M) : Nat → V → Nat
  | 0, _ => 1
  | L + 1, v => total (fun m => orZero (late δ ms L) (δ v m)) ms

/-- The mean number of pushes before the exit, at most `L`, times `d ^ L`. -/
def wait (δ : V → M → Option V) (ms : List M) : Nat → V → Nat
  | 0, _ => 0
  | L + 1, v => ms.length ^ (L + 1) + total (fun m => orZero (wait δ ms L) (δ v m)) ms

theorem orZero_le {f g : V → Nat} (h : ∀ v, f v ≤ g v) (o : Option V) : orZero f o ≤ orZero g o := by
  cases o with
  | none => exact Nat.le_refl _
  | some v => exact h v

theorem orZero_mul (c : Nat) (f : V → Nat) (o : Option V) :
    orZero (fun v => c * f v) o = c * orZero f o := by
  cases o <;> simp [orZero]

theorem late_le (δ : V → M → Option V) (ms : List M) : ∀ L v, late δ ms L v ≤ ms.length ^ L
  | 0, _ => Nat.le_refl _
  | L + 1, v => by
    have := total_le (l := ms) (f := fun m => orZero (late δ ms L) (δ v m))
      (g := fun _ => ms.length ^ L) (fun m _ => by
        show orZero (late δ ms L) (δ v m) ≤ _
        cases δ v m with
        | none => exact Nat.zero_le _
        | some x => exact late_le δ ms L x)
    rw [total_const] at this
    rw [late, Nat.pow_succ, Nat.mul_comm]; exact this

theorem late_wait (δ : V → M → Option V) (ms : List M) : ∀ L v, L * late δ ms L v ≤ wait δ ms L v
  | 0, _ => by simp
  | L + 1, v => by
    have h := total_le (l := ms) (f := fun m => L * orZero (late δ ms L) (δ v m))
      (g := fun m => orZero (wait δ ms L) (δ v m)) (fun m _ => by
        show L * orZero _ _ ≤ _
        rw [← orZero_mul]; exact orZero_le (late_wait δ ms L) _)
    rw [total_mul] at h
    have h' := late_le δ ms (L + 1) v
    rw [Nat.succ_mul, wait]
    rw [late] at h' ⊢
    omega

theorem wait_mono (δ : V → M → Option V) (ms : List M) :
    ∀ L v, ms.length * wait δ ms L v ≤ wait δ ms (L + 1) v
  | 0, _ => by simp [wait]
  | L + 1, v => by
    have h := total_le (l := ms) (f := fun m => ms.length * orZero (wait δ ms L) (δ v m))
      (g := fun m => orZero (wait δ ms (L + 1)) (δ v m)) (fun m _ => by
        show ms.length * orZero _ _ ≤ _
        rw [← orZero_mul]; exact orZero_le (wait_mono δ ms L) _)
    rw [total_mul] at h
    rw [wait, wait, Nat.mul_add, ← Nat.pow_succ']
    exact Nat.add_le_add_left h _

/-- A long way down has a gap: some interval of length `C` below the value of `p` is not met. -/
theorem gap (f : V → Nat) (C : Nat) (vs : List V) (p : V) (hp : p ∈ vs) (big : vs.length * C < f p) :
    ∃ i, i < vs.length ∧ ∀ v ∈ vs, i * C < f v → (i + 1) * C < f v := by
  refine Classical.byContradiction fun no => ?_
  have step : ∀ i, i ≤ vs.length → (vs.filter fun v => decide (i * C < f v)).length + i ≤ vs.length := by
    intro i
    induction i with
    | zero => intro _; simpa using List.length_filter_le _ vs
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have : ∃ v ∈ vs, i * C < f v ∧ ¬ (i + 1) * C < f v := by
        refine Classical.byContradiction fun h => no ⟨i, by omega, fun v hv hv' => ?_⟩
        exact Classical.byContradiction fun h' => h ⟨v, hv, hv', h'⟩
      obtain ⟨v, hv, h1, h2⟩ := this
      have _mono : i * C ≤ (i + 1) * C := Nat.mul_le_mul_right _ (by omega)
      have key : ∀ l : List V, v ∈ l → (l.filter fun v => decide ((i + 1) * C < f v)).length + 1 ≤
          (l.filter fun v => decide (i * C < f v)).length := by
        intro l
        have weak : ∀ l : List V, (l.filter fun v => decide ((i + 1) * C < f v)).length ≤
            (l.filter fun v => decide (i * C < f v)).length := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            by_cases ha : (i + 1) * C < f a
            · have hb : i * C < f a := by omega
              simp only [List.filter_cons, ha, hb, decide_True, if_true, List.length_cons]; omega
            · by_cases hb : i * C < f a
              · simp only [List.filter_cons, ha, hb, decide_True, decide_False, if_true, List.length_cons]
                simp only [Bool.false_eq_true, if_false]; omega
              · simpa only [List.filter_cons, ha, hb, decide_False, Bool.false_eq_true, if_false] using ih
        induction l with
        | nil => simp
        | cons a l ihl =>
          intro hm
          rcases List.mem_cons.1 hm with rfl | hm
          · have := weak l
            simp only [List.filter_cons, h1, h2, decide_True, decide_False, if_true, List.length_cons,
              Bool.false_eq_true, if_false]; omega
          · have ihl := ihl hm
            by_cases ha : (i + 1) * C < f a
            · have hb : i * C < f a := by omega
              simp only [List.filter_cons, ha, hb, decide_True, if_true, List.length_cons]; omega
            · by_cases hb : i * C < f a
              · simp only [List.filter_cons, ha, hb, decide_True, decide_False, if_true, List.length_cons]
                simp only [Bool.false_eq_true, if_false]; omega
              · simpa only [List.filter_cons, ha, hb, decide_False, Bool.false_eq_true, if_false] using ihl
      have := key vs hv
      omega
  have h := step vs.length (Nat.le_refl _)
  have : p ∈ vs.filter fun v => decide (vs.length * C < f v) := List.mem_filter.2 ⟨hp, by simpa using big⟩
  have := List.length_pos_of_mem this
  omega

theorem filter_lt {α : Type} (q : α → Bool) : ∀ (l : List α) (a : α), a ∈ l → q a = false →
    (l.filter q).length < l.length
  | b :: l, a, h, hq => by
    rcases List.mem_cons.1 h with rfl | h
    · have := List.length_filter_le q l
      simp only [List.filter_cons, hq, Bool.false_eq_true, if_false, List.length_cons]; omega
    · have := filter_lt q l a h hq
      rw [List.filter_cons]
      split <;> simp only [List.length_cons] <;> omega

/-- A collection of places that no push leaves cannot reach the exit. -/
theorem closed_stays (δ : V → M → Option V) (A : V → Prop)
    (cl : ∀ v m, A v → ∃ w, δ v m = some w ∧ A w) : ∀ (u : List M) v, A v → ∃ w, follow δ u v = some w ∧ A w
  | [], v, h => ⟨v, rfl, h⟩
  | m :: u, v, h => by
    obtain ⟨w, hw, aw⟩ := cl v m h
    obtain ⟨x, hx, ax⟩ := closed_stays δ A cl u w aw
    exact ⟨x, by rw [follow, hw]; exact hx, ax⟩

open Classical in
/-- **Mean time to the exit.** In a tight system with `n` places and `d` pushes, random pushes reach
the exit after at most `n * (n * d)` pushes on average, from every place that can reach it. -/
theorem wait_le (δ : V → M → Option V) (tight : Tight δ) (vs : List V) (nv : vs.Nodup)
    (cv : ∀ v, v ∈ vs) (ms : List M) (nm : ms.Nodup) (cm : ∀ m, m ∈ ms) (p : V) (ex : CanExit δ p) (L : Nat) :
    wait δ ms L p ≤ vs.length * (vs.length * ms.length * ms.length ^ L) := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨slot, hs⟩ := tight
  let C := vs.length * ms.length * ms.length ^ L
  let H := wait δ ms L
  obtain ⟨i, hi, hgap⟩ := gap H C vs p (cv p) (Nat.lt_of_not_le no)
  let A : V → Prop := fun v => i * C < H v
  have pA : A p := by
    have : i * C ≤ vs.length * C := Nat.mul_le_mul_right _ (by omega)
    have h : vs.length * C < H p := Nat.lt_of_not_le no
    show i * C < H p
    omega
  -- the places above the gap form a closed collection
  have cl : ∀ v m, A v → ∃ w, δ v m = some w ∧ A w := by
    intro v0 m0 h0
    refine Classical.byContradiction fun out => ?_
    let as := vs.filter fun v => decide (A v)
    have mas : ∀ v, v ∈ as ↔ A v := fun v => by simp [as, cv v]
    let xs := pairs as ms
    have nxs : xs.Nodup := nodup_pairs (nv.filter _) nm
    let good : V × M → Prop := fun x => ∃ w, δ x.1 x.2 = some w ∧ A w
    let gs := xs.filter fun x => decide (good x)
    let val : V × M → Nat := fun x => orZero H (δ x.1 x.2)
    -- split the sum
    have split : ∀ l : List (V × M), total val l + (l.filter fun x => decide (good x)).length * (i * C) ≤
        total val (l.filter fun x => decide (good x)) + l.length * (i * C) := by
      intro l
      induction l with
      | nil => simp [total]
      | cons x l ih =>
        by_cases hx : good x
        · simp only [List.filter_cons, hx, decide_True, if_true, List.length_cons, Nat.succ_mul, total]; omega
        · have : val x ≤ i * C := by
            show orZero H (δ x.1 x.2) ≤ _
            cases e : δ x.1 x.2 with
            | none => exact Nat.zero_le _
            | some w => exact Nat.le_of_not_lt fun h => hx ⟨w, e, h⟩
          simp only [List.filter_cons, hx, decide_False, Bool.false_eq_true, if_false, List.length_cons,
            Nat.succ_mul, total]; omega
    have lt : gs.length < xs.length :=
      filter_lt _ xs (v0, m0) (mem_pairs.2 ⟨(mas v0).2 h0, cm m0⟩) (decide_eq_false out)
    let φ : V × M → V × M := fun x => ((δ x.1 x.2).getD x.1, slot x.1 x.2)
    have gg : ∀ x ∈ gs, good x := fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2
    have inj := total_inj (fun x : V × M => H x.1) ((i + 1) * C + 1) φ gs xs (nxs.filter _)
      (by
        intro x hx y hy e
        obtain ⟨w, hw, _⟩ := gg x hx
        obtain ⟨w', hw', _⟩ := gg y hy
        have e1 := (Prod.mk.inj e).1
        have e2 := (Prod.mk.inj e).2
        rw [hw, hw'] at e1
        have e1 : w = w' := e1
        subst e1
        have := hs _ _ _ _ _ hw hw' e2
        exact Prod.ext this.1 this.2)
      (by
        intro x hx
        obtain ⟨w, hw, aw⟩ := gg x hx
        refine mem_pairs.2 ⟨(mas _).2 ?_, cm _⟩
        show A ((δ x.1 x.2).getD x.1)
        rw [hw]; exact aw)
      (fun x hx => hgap x.1 (cv _) ((mas _).1 (mem_pairs.1 hx).1))
    have same : total (fun x => H (φ x).1) gs = total val gs := by
      have : ∀ l : List (V × M), (∀ x ∈ l, good x) → total (fun x => H (φ x).1) l = total val l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x l ih =>
          intro h
          obtain ⟨w, hw, _⟩ := h x (List.mem_cons_self _ _)
          have : H (φ x).1 = val x := by
            show H ((δ x.1 x.2).getD x.1) = orZero H (δ x.1 x.2)
            rw [hw]; rfl
          simp only [total, this, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
      exact this gs gg
    rw [same] at inj
    have sp := split xs
    -- sums over the collection
    have full : total (fun x : V × M => H x.1) xs = ms.length * total H as := by
      rw [total_pairs]
      simp only [total_const]
      rw [total_mul]
    have next : total (wait δ ms (L + 1)) as = as.length * ms.length ^ (L + 1) + total val xs := by
      rw [total_pairs, ← total_const, ← total_add]
      rfl
    have mono := total_le (l := as) (f := fun v => ms.length * H v) (g := wait δ ms (L + 1))
      (fun v _ => wait_mono δ ms L v)
    rw [total_mul, next] at mono
    rw [full] at inj
    have small : as.length * ms.length ^ (L + 1) ≤ C := by
      have : as.length ≤ vs.length := List.length_filter_le _ _
      have := Nat.mul_le_mul_right (ms.length ^ (L + 1)) this
      rw [Nat.pow_succ'] at this ⊢
      rw [← Nat.mul_assoc] at this ⊢
      rw [← Nat.mul_assoc] at this
      exact this
    obtain ⟨b, hb⟩ : ∃ b, xs.length = gs.length + 1 + b := ⟨xs.length - gs.length - 1, by omega⟩
    have hsp : total val xs + gs.length * (i * C) ≤ total val gs + xs.length * (i * C) := sp
    rw [hb] at hsp inj
    have e1 : (i + 1) * C + 1 = i * C + (C + 1) := by rw [Nat.succ_mul]; omega
    rw [e1] at inj
    generalize i * C = t at inj hsp
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at inj hsp
    omega
  obtain ⟨u, hu⟩ := ex
  obtain ⟨w, hw, _⟩ := closed_stays δ A cl u p pA
  rw [hu] at hw
  exact absurd hw (by simp)

open Classical in
/-- A push never leads from a place that can reach the exit to one that cannot. -/
theorem exit_stays (δ : V → M → Option V) (tight : Tight δ) (vs : List V) (nv : vs.Nodup)
    (cv : ∀ v, v ∈ vs) (ms : List M) (nm : ms.Nodup) (cm : ∀ m, m ∈ ms) (v : V) (m : M) (w : V)
    (ex : CanExit δ v) (h : δ v m = some w) : CanExit δ w := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨slot, hs⟩ := tight
  have cl : ∀ x a, ¬ CanExit δ x → ∃ y, δ x a = some y ∧ ¬ CanExit δ y := by
    intro x a hx
    cases e : δ x a with
    | none => exact absurd ⟨[a], by simp [follow, e]⟩ hx
    | some y => exact ⟨y, rfl, fun ⟨u, hu⟩ => hx ⟨a :: u, by simpa [follow, e] using hu⟩⟩
  let bs := vs.filter fun x => decide (¬ CanExit δ x)
  have mbs : ∀ x, x ∈ bs ↔ ¬ CanExit δ x := fun x => by simp [bs, cv x]
  have nb : (pairs bs ms).Nodup := nodup_pairs (nv.filter _) nm
  have all : ∀ x ∈ (v, m) :: pairs bs ms, ∃ y, δ x.1 x.2 = some y ∧ ¬ CanExit δ y := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w, h, no⟩
    · exact cl _ _ ((mbs _).1 (mem_pairs.1 hx).1)
  have := length_inj (fun x : V × M => ((δ x.1 x.2).getD x.1, slot x.1 x.2)) ((v, m) :: pairs bs ms)
    (pairs bs ms)
    (by
      rw [List.nodup_cons]
      exact ⟨fun hx => (mbs _).1 (mem_pairs.1 hx).1 ex, nb⟩)
    (by
      intro x hx y hy e
      obtain ⟨a, ha, _⟩ := all x hx
      obtain ⟨b, hb, _⟩ := all y hy
      have e1 := (Prod.mk.inj e).1
      have e2 := (Prod.mk.inj e).2
      rw [ha, hb] at e1
      have e1 : a = b := e1
      subst e1
      have := hs _ _ _ _ _ ha hb e2
      exact Prod.ext this.1 this.2)
    (by
      intro x hx
      obtain ⟨a, ha, na⟩ := all x hx
      refine mem_pairs.2 ⟨(mbs _).2 ?_, cm _⟩
      show ¬ CanExit δ ((δ x.1 x.2).getD x.1)
      rw [ha]; exact na)
  exact Nat.not_succ_le_self _ this

/-- The places reached by the members of a family that have not left yet. -/
def rest (δ : I → V → M → Option V) (w : List M) (T : List (I × V)) : List (I × V) :=
  T.filterMap fun x => (follow (δ x.1) w x.2).map fun v => (x.1, v)

theorem rest_cons (δ : I → V → M → Option V) (m : M) (w : List M) (T : List (I × V)) :
    rest δ (m :: w) T = rest δ w (rest δ [m] T) := by
  unfold rest
  rw [List.filterMap_filterMap]
  congr 1
  funext x
  show Option.map _ ((δ x.1 x.2 m).bind (follow (δ x.1) w)) = _
  cases h : δ x.1 x.2 m <;> simp [follow, h]

theorem total_rest (δ : I → V → M → Option V) (m : M) (F : I → V → Nat) (T : List (I × V)) :
    total (fun x => F x.1 x.2) (rest δ [m] T) = total (fun x : I × V => orZero (F x.1) (δ x.1 x.2 m)) T := by
  induction T with
  | nil => rfl
  | cons x T ih =>
    have f1 : follow (δ x.1) [m] x.2 = δ x.1 x.2 m := by
      show (δ x.1 x.2 m).bind _ = _
      cases δ x.1 x.2 m <;> rfl
    cases h : δ x.1 x.2 m with
    | none =>
      have e : rest δ [m] (x :: T) = rest δ [m] T := List.filterMap_cons_none (by rw [f1, h]; rfl)
      rw [e, ih, total, h]; simp [orZero]
    | some v =>
      have e : rest δ [m] (x :: T) = (x.1, v) :: rest δ [m] T := List.filterMap_cons_some (by rw [f1, h]; rfl)
      rw [e, total, total, ih, h]; rfl

/-- Some list of length `L` does at least as well as the average. -/
theorem good_list (δ : I → V → M → Option V) (ms : List M) (ne : ms ≠ []) : ∀ (L : Nat) (T : List (I × V)),
    ∃ w : List M, w.length = L ∧
      (rest δ w T).length * ms.length ^ L ≤ total (fun x => late (δ x.1) ms L x.2) T
  | 0, T => ⟨[], rfl, by
      have : rest δ [] T = T := by
        unfold rest
        have : (fun x : I × V => (follow (δ x.1) [] x.2).map fun v => (x.1, v)) = some := by
          funext x; rfl
        rw [this, List.filterMap_some]
      rw [this]
      simp only [late, total_const]; simp⟩
  | L + 1, T => by
    obtain ⟨m, _, hm⟩ := below_average
      (fun m => total (fun x : I × V => orZero (late (δ x.1) ms L) (δ x.1 x.2 m)) T) ms ne
    obtain ⟨w, hw, le⟩ := good_list δ ms ne L (rest δ [m] T)
    refine ⟨m :: w, by simp [hw], ?_⟩
    rw [rest_cons]
    have e := total_rest δ m (fun i => late (δ i) ms L) T
    rw [e] at le
    have := Nat.mul_le_mul_left ms.length le
    have sw : total (fun x : I × V => late (δ x.1) ms (L + 1) x.2) T =
        total (fun m => total (fun x : I × V => orZero (late (δ x.1) ms L) (δ x.1 x.2 m)) T) ms := by
      rw [← total_comm]; rfl
    rw [sw, Nat.pow_succ, Nat.mul_comm (ms.length ^ L), ← Nat.mul_assoc, Nat.mul_comm _ ms.length, Nat.mul_assoc]
    exact Nat.le_trans this hm

/-- Halving: each round of `2 n² d` pushes lets half of the members leave. -/
theorem halving (δ : I → V → M → Option V) (vs : List V) (nv : vs.Nodup)
    (cv : ∀ v, v ∈ vs) (ms : List M) (nm : ms.Nodup) (cm : ∀ m, m ∈ ms) :
    ∀ (k : Nat) (T : List (I × V)), T.length < 2 ^ k → (∀ x ∈ T, Tight (δ x.1) ∧ CanExit (δ x.1) x.2) →
    ∃ w : List M, w.length = 2 * (vs.length * (vs.length * ms.length)) * k ∧
      ∀ x ∈ T, follow (δ x.1) w x.2 = none
  | 0, T, lt, _ => ⟨[], by simp, by
      have : T = [] := List.length_eq_zero.1 (by rw [Nat.pow_zero] at lt; omega)
      subst this; simp⟩
  | k + 1, T, lt, hT => by
    let L := 2 * (vs.length * (vs.length * ms.length))
    by_cases ne : ms = []
    · -- without pushes nobody can leave
      have : T = [] := by
        cases T with
        | nil => rfl
        | cons x T =>
          obtain ⟨w, hw⟩ := (hT x (List.mem_cons_self _ _)).2
          cases w with
          | nil => exact absurd hw (by simp [follow])
          | cons m w => exact absurd (cm m) (by simp [ne])
      subst this
      exact ⟨[], by simp [ne], by simp⟩
    by_cases nev : vs = []
    · have : T = [] := by
        cases T with
        | nil => rfl
        | cons x T => exact absurd (cv x.2) (by simp [nev])
      subst this
      exact ⟨[], by simp [nev], by simp⟩
    obtain ⟨w, hw, le⟩ := good_list δ ms ne L T
    have dpos : 0 < ms.length := List.length_pos.2 ne
    have npos : 0 < vs.length := List.length_pos.2 nev
    have Dpos : 0 < ms.length ^ L := Nat.pos_pow_of_pos _ dpos
    have half : ∀ x ∈ T, 2 * late (δ x.1) ms L x.2 ≤ ms.length ^ L := by
      intro x hx
      have h1 := late_wait (δ x.1) ms L x.2
      have h2 := wait_le (δ x.1) (hT x hx).1 vs nv cv ms nm cm x.2 (hT x hx).2 L
      have qpos : 0 < vs.length * (vs.length * ms.length) := Nat.mul_pos npos (Nat.mul_pos npos dpos)
      have h3 : vs.length * (vs.length * ms.length) * (2 * late (δ x.1) ms L x.2) ≤
          vs.length * (vs.length * ms.length) * ms.length ^ L := by
        have e1 : vs.length * (vs.length * ms.length) * (2 * late (δ x.1) ms L x.2) =
            L * late (δ x.1) ms L x.2 := by
          show _ = 2 * (vs.length * (vs.length * ms.length)) * _
          rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
        have e2 : vs.length * (vs.length * ms.length) * ms.length ^ L =
            vs.length * (vs.length * ms.length * ms.length ^ L) := Nat.mul_assoc _ _ _
        rw [e1, e2]
        exact Nat.le_trans h1 h2
      exact Nat.le_of_mul_le_mul_left h3 qpos
    have sum := total_le (l := T) (f := fun x => 2 * late (δ x.1) ms L x.2) (g := fun _ => ms.length ^ L) half
    rw [total_mul, total_const] at sum
    have hcount : 2 * (rest δ w T).length ≤ T.length := by
      have : (2 * (rest δ w T).length) * ms.length ^ L ≤ T.length * ms.length ^ L := by
        rw [Nat.mul_assoc]
        exact Nat.le_trans (Nat.mul_le_mul_left 2 le) sum
      rw [Nat.mul_comm _ (ms.length ^ L), Nat.mul_comm _ (ms.length ^ L)] at this
      exact Nat.le_of_mul_le_mul_left this Dpos
    have stay : ∀ x ∈ rest δ w T, Tight (δ x.1) ∧ CanExit (δ x.1) x.2 := by
      intro y hy
      obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hy
      cases h : follow (δ x.1) w x.2 with
      | none => simp [h] at e
      | some v =>
        simp only [h, Option.map_some', Option.some.injEq] at e
        subst e
        refine ⟨(hT x hx).1, ?_⟩
        have : ∀ (u : List M) (p q : V), CanExit (δ x.1) p → follow (δ x.1) u p = some q →
            CanExit (δ x.1) q := by
          intro u
          induction u with
          | nil => intro p q h e; exact Option.some.inj e ▸ h
          | cons m u ih =>
            intro p q h e
            cases e' : δ x.1 p m with
            | none => simp [follow, e'] at e
            | some r =>
              exact ih r q (exit_stays (δ x.1) (hT x hx).1 vs nv cv ms nm cm p m r h e')
                (by simpa [follow, e'] using e)
        exact this w _ _ (hT x hx).2 h
    obtain ⟨u, hu, hall⟩ := halving δ vs nv cv ms nm cm k (rest δ w T) (by rw [Nat.pow_succ] at lt; omega) stay
    refine ⟨w ++ u, by rw [List.length_append, hw, hu, Nat.mul_succ]; exact Nat.add_comm _ _, ?_⟩
    intro x hx
    rw [follow_append]
    cases h : follow (δ x.1) w x.2 with
    | none => rfl
    | some v => exact hall (x.1, v) (List.mem_filterMap.2 ⟨x, hx, by simp [h]⟩)

open Classical in
/-- **One list for a family.** There are `c` systems on the same `n` places with the same `d`
pushes, and `c * n < 2 ^ k`. Then one list of `2 n² d k` pushes reaches the exit in every tight
system of the family, from every place from which the exit can be reached. -/
theorem one_list_for_all {c n d : Nat} (δ : I → V → M → Option V) (hI : Listing I c) (hV : Listing V n)
    (hM : Listing M d) (k : Nat) (few : c * n < 2 ^ k) :
    ∃ w : List M, w.length = 2 * (n * (n * d)) * k ∧
      ∀ i, Tight (δ i) → ∀ v, CanExit (δ i) v → follow (δ i) w v = none := by
  obtain ⟨is, _, rfl, ci⟩ := hI
  obtain ⟨vs, nv, rfl, cv⟩ := hV
  obtain ⟨ms, nm, rfl, cm⟩ := hM
  let T := (pairs is vs).filter fun x => decide (Tight (δ x.1) ∧ CanExit (δ x.1) x.2)
  obtain ⟨w, hw, h⟩ := halving δ vs nv cv ms nm cm k T
    (Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [length_pairs]; exact few))
    (fun x hx => of_decide_eq_true (List.mem_filter.1 hx).2)
  exact ⟨w, hw, fun i ti v hv => h (i, v) (List.mem_filter.2 ⟨mem_pairs.2 ⟨ci i, cv v⟩, decide_eq_true ⟨ti, hv⟩⟩)⟩

end Engine

/-! ### Boxes: what the player can ever notice -/

section Boxes
variable {S S' M O : Type}

/-- Every push can be taken back, and different pushes are taken back by different pushes. The
player need not know which push takes back which. -/
def Paired (B : Hidden S M O) : Prop :=
  ∃ back : M → M, (∀ m m', back m = back m' → m = m') ∧ ∀ m s t, B.go m s = some t → B.go (back m) t = some s

/-- Every push takes itself back. -/
def OwnInverse (B : Hidden S M O) : Prop := ∀ m s t, B.go m s = some t → B.go m t = some s

theorem Paired.reversible {B : Hidden S M O} (h : Paired B) : B.Reversible := by
  obtain ⟨back, _, h⟩ := h; exact ⟨back, h⟩

/-- The box has at most `N` states. -/
def AtMost (S : Type) (N : Nat) : Prop := ∃ code : S → Fin N, ∀ a b, code a = code b → a = b

/-- The answers to a list of pushes. `answer` is `B.feel` or `B.hush`. -/
def record {A : Type} (B : Hidden S M O) (answer : M → S → A) : List M → S → List A
  | [], _ => []
  | m :: w, s => answer m s :: record B answer w (B.step m s)

/-- Nothing that the player can do with **feel** will ever show a difference. -/
def Alike (B : Hidden S M O) (s : S) (B' : Hidden S' M O) (t : S') : Prop :=
  B.see s = B'.see t ∧ ∀ w, record B B.feel w s = record B' B'.feel w t

/-- The same with **silent** blocks. -/
def HushAlike (B : Hidden S M O) (s : S) (B' : Hidden S' M O) (t : S') : Prop :=
  B.see s = B'.see t ∧ ∀ w, record B B.hush w s = record B' B'.hush w t

theorem run_append (B : Hidden S M O) (u w : List M) (s : S) : B.run (u ++ w) s = B.run w (B.run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem record_append {A : Type} (B : Hidden S M O) (answer : M → S → A) (u w : List M) (s : S) :
    record B answer (u ++ w) s = record B answer u s ++ record B answer w (B.run u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons m _ ih => exact congrArg (answer m s :: ·) (ih (B.step m s))

theorem record_length {A : Type} (B : Hidden S M O) (answer : M → S → A) (w : List M) (s : S) :
    (record B answer w s).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons m w ih => simp [record, ih]

/-- States that are alike stay alike. -/
theorem Alike.run {B : Hidden S M O} {s : S} {B' : Hidden S' M O} {t : S'} (h : Alike B s B' t) (u : List M) :
    Alike B (B.run u s) B' (B'.run u t) := by
  constructor
  · induction u generalizing s t with
    | nil => exact h.1
    | cons m _ ih =>
      refine ih ⟨?_, fun w => ?_⟩
      · have := h.2 [m]
        simp only [record, List.cons.injEq, and_true] at this
        exact (Prod.mk.inj this).2
      · exact (List.cons.inj (h.2 (m :: w))).2
  · intro w
    have := h.2 (u ++ w)
    rw [record_append, record_append] at this
    exact (List.append_inj this (by rw [record_length, record_length])).2

end Boxes

/-! ### Two boxes side by side

The states of both boxes are numbered from 0 to N-1. The layouts are then two tables, and a third
table says which states look the same. -/

section SideBySide
variable {N d : Nat}

abbrev Table (N d : Nat) := Fin d → Fin N → Option (Fin N)

/-- Two boxes under the same pushes, with feel. The exit is the first difference. -/
def side (i : (Table N d × Table N d) × (Fin N → Fin N → Bool)) (v : Fin N × Fin N) (m : Fin d) :
    Option (Fin N × Fin N) :=
  match i.1.1 m v.1, i.1.2 m v.2 with
  | some a, some b => if i.2 a b = true then some (a, b) else none
  | none, none => some v
  | _, _ => none

/-- The same when a blocked push is silent. -/
def hushSide (i : (Table N d × Table N d) × (Fin N → Fin N → Bool)) (v : Fin N × Fin N) (m : Fin d) :
    Option (Fin N × Fin N) :=
  if i.2 ((i.1.1 m v.1).getD v.1) ((i.1.2 m v.2).getD v.2) = true then
    some ((i.1.1 m v.1).getD v.1, (i.1.2 m v.2).getD v.2) else none

/-- Pushes of a table can be taken back by different pushes. -/
def TablePaired (g : Table N d) : Prop :=
  ∃ back : Fin d → Fin d, (∀ m m', back m = back m' → m = m') ∧ ∀ m a b, g m a = some b → g (back m) b = some a

/-- **Until the first difference two boxes move reversibly.** An arrival by a push that moved both is
named by the push that takes it back. A push that was blocked for both is named by itself. So no
two arrivals have the same name. -/
theorem side_tight {i : (Table N d × Table N d) × (Fin N → Fin N → Bool)}
    (h1 : TablePaired i.1.1) (h2 : TablePaired i.1.2) : Tight (side i) := by
  obtain ⟨b1, inj1, h1⟩ := h1
  obtain ⟨b2, _, h2⟩ := h2
  refine ⟨fun v m => if (i.1.1 m v.1).isSome then b1 m else m, ?_⟩
  rintro ⟨s, t⟩ m ⟨s', t'⟩ m' ⟨x, y⟩ e e' slot
  have cases : ∀ (s t : Fin N) (m : Fin d), side i (s, t) m = some (x, y) →
      (i.1.1 m s = some x ∧ i.1.2 m t = some y) ∨ (i.1.1 m s = none ∧ i.1.2 m t = none ∧ s = x ∧ t = y) := by
    intro s t m e
    unfold side at e
    simp only at e
    split at e
    · rename_i a b ha hb
      split at e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inl ⟨ha, hb⟩
      · exact absurd e (by simp)
    · rename_i ha hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e); exact Or.inr ⟨ha, hb, rfl, rfl⟩
    · exact absurd e (by simp)
  rcases cases s t m e with ⟨a1, a2⟩ | ⟨a1, a2, rfl, rfl⟩ <;>
    rcases cases s' t' m' e' with ⟨c1, c2⟩ | ⟨c1, c2, e1, e2⟩
  · simp only [a1, c1, Option.isSome_some, if_true] at slot
    have hm := inj1 _ _ slot
    subst hm
    have p1 := h1 _ _ _ a1; rw [h1 _ _ _ c1] at p1
    have p2 := h2 _ _ _ a2; rw [h2 _ _ _ c2] at p2
    exact ⟨Prod.ext (Option.some.inj p1).symm (Option.some.inj p2).symm, rfl⟩
  · simp only [a1, c1, Option.isSome_some, if_true, Option.isSome_none, Bool.false_eq_true, if_false] at slot
    have := h1 _ _ _ a1
    subst e1; subst slot
    rw [c1] at this; exact absurd this (by simp)
  · simp only [a1, c1, Option.isSome_some, if_true, Option.isSome_none, Bool.false_eq_true, if_false] at slot
    have := h1 _ _ _ c1
    subst slot
    rw [a1] at this; exact absurd this (by simp)
  · simp only [a1, c1, Option.isSome_none, Bool.false_eq_true, if_false] at slot
    subst e1; subst e2
    exact ⟨rfl, slot⟩

/-- If every push takes itself back, a push moves the states around without ever bringing two
together, blocked or not. So silence does no harm. -/
theorem hushSide_tight {i : (Table N d × Table N d) × (Fin N → Fin N → Bool)}
    (h1 : ∀ m a b, i.1.1 m a = some b → i.1.1 m b = some a)
    (h2 : ∀ m a b, i.1.2 m a = some b → i.1.2 m b = some a) : Tight (hushSide i) := by
  have inj : ∀ g : Table N d, (∀ m a b, g m a = some b → g m b = some a) →
      ∀ m a b, (g m a).getD a = (g m b).getD b → a = b := by
    intro g h m a b e
    cases ha : g m a with
    | none =>
      cases hb : g m b with
      | none => simpa [ha, hb] using e
      | some y =>
        simp only [ha, hb, Option.getD_none, Option.getD_some] at e
        have := h _ _ _ hb; rw [← e, ha] at this; exact absurd this (by simp)
    | some x =>
      cases hb : g m b with
      | none =>
        simp only [ha, hb, Option.getD_none, Option.getD_some] at e
        have := h _ _ _ ha; rw [e, hb] at this; exact absurd this (by simp)
      | some y =>
        simp only [ha, hb, Option.getD_some] at e
        have p := h _ _ _ ha; rw [e, h _ _ _ hb] at p; exact (Option.some.inj p).symm
  refine ⟨fun _ m => m, ?_⟩
  rintro ⟨s, t⟩ m ⟨s', t'⟩ m' w e e' rfl
  unfold hushSide at e e'
  simp only at e e'
  split at e
  · split at e'
    · have := e.trans e'.symm
      obtain ⟨p, q⟩ := Prod.mk.inj (Option.some.inj this)
      exact ⟨Prod.ext (inj _ h1 m _ _ p) (inj _ h2 m _ _ q), rfl⟩
    · exact absurd e' (by simp)
  · exact absurd e (by simp)

end SideBySide

/-! ### From boxes to tables -/

section Tables
variable {S S' O : Type} {N d : Nat}

open Classical in
/-- The box `B` with its states numbered. Unused numbers are blocked. -/
noncomputable def table (B : Hidden S (Fin d) O) (code : S → Fin N) : Table N d := fun m a =>
  if h : ∃ s, code s = a then (B.go m (choose h)).map code else none

theorem table_code (B : Hidden S (Fin d) O) {code : S → Fin N} (inj : ∀ a b, code a = code b → a = b)
    (m : Fin d) (s : S) : table B code m (code s) = (B.go m s).map code := by
  have h : ∃ x, code x = code s := ⟨s, rfl⟩
  unfold table
  rw [dif_pos h, inj _ _ (Classical.choose_spec h)]

theorem table_some (B : Hidden S (Fin d) O) {code : S → Fin N} (inj : ∀ a b, code a = code b → a = b)
    {m : Fin d} {a b : Fin N} (e : table B code m a = some b) :
    ∃ s t, code s = a ∧ code t = b ∧ B.go m s = some t := by
  by_cases h : ∃ s, code s = a
  · obtain ⟨s, rfl⟩ := h
    rw [table_code B inj] at e
    cases g : B.go m s with
    | none => simp [g] at e
    | some t => exact ⟨s, t, rfl, by simpa [g] using e, g⟩
  · unfold table at e; rw [dif_neg h] at e; exact absurd e (by simp)

open Classical in
/-- Which numbers stand for states that look the same. -/
noncomputable def looks (B : Hidden S (Fin d) O) (code : S → Fin N) (B' : Hidden S' (Fin d) O)
    (code' : S' → Fin N) : Fin N → Fin N → Bool := fun a b =>
  decide (∃ s t, code s = a ∧ code' t = b ∧ B.see s = B'.see t)

theorem looks_code (B : Hidden S (Fin d) O) {code : S → Fin N} (inj : ∀ a b, code a = code b → a = b)
    (B' : Hidden S' (Fin d) O) {code' : S' → Fin N} (inj' : ∀ a b, code' a = code' b → a = b) (s : S) (t : S') :
    looks B code B' code' (code s) (code' t) = true ↔ B.see s = B'.see t := by
  unfold looks
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨a, b, ha, hb, e⟩
    rw [← inj _ _ ha, ← inj' _ _ hb]; exact e
  · intro e; exact ⟨s, t, rfl, rfl, e⟩

/-- The side by side system leaves exactly when the two records differ. -/
theorem side_record (B : Hidden S (Fin d) O) {code : S → Fin N} (inj : ∀ a b, code a = code b → a = b)
    (B' : Hidden S' (Fin d) O) {code' : S' → Fin N} (inj' : ∀ a b, code' a = code' b → a = b) :
    ∀ (w : List (Fin d)) (s : S) (t : S'), B.see s = B'.see t →
      (follow (side ((table B code, table B' code'), looks B code B' code')) w (code s, code' t) = none ↔
        record B B.feel w s ≠ record B' B'.feel w t)
  | [], s, t, _ => by simp [follow, record]
  | m :: w, s, t, eq => by
    have e1 := table_code B inj m s
    have e2 := table_code B' inj' m t
    have f1 : B.step m s = (B.go m s).getD s := rfl
    have f2 : B'.step m t = (B'.go m t).getD t := rfl
    have ih := side_record B inj B' inj' w
    show (side _ (code s, code' t) m).bind (follow (side _) w) = none ↔ B.feel m s :: _ ≠ B'.feel m t :: _
    generalize follow (side _) w = F at ih ⊢
    unfold side
    simp only [e1, e2, Hidden.feel]
    cases g : B.go m s with
    | none =>
      cases g' : B'.go m t with
      | none =>
        rw [f1, f2, g, g']
        simp only [Option.map_none', Option.getD_none, Option.some_bind, Option.isSome_none, eq]
        rw [ih s t eq]
        simp
      | some y => simp
    | some x =>
      cases g' : B'.go m t with
      | none => simp
      | some y =>
        rw [f1, f2, g, g']
        simp only [Option.map_some', Option.getD_some, Option.isSome_some]
        by_cases h : B.see x = B'.see y
        · rw [if_pos ((looks_code B inj B' inj' x y).2 h), Option.some_bind, ih x y h]
          simp [h]
        · rw [if_neg (fun c => h ((looks_code B inj B' inj' x y).1 c))]
          simp [h]

theorem hushSide_record (B : Hidden S (Fin d) O) {code : S → Fin N} (inj : ∀ a b, code a = code b → a = b)
    (B' : Hidden S' (Fin d) O) {code' : S' → Fin N} (inj' : ∀ a b, code' a = code' b → a = b) :
    ∀ (w : List (Fin d)) (s : S) (t : S'),
      (follow (hushSide ((table B code, table B' code'), looks B code B' code')) w (code s, code' t) = none ↔
        record B B.hush w s ≠ record B' B'.hush w t)
  | [], s, t => by simp [follow, record]
  | m :: w, s, t => by
    have e1 : (table B code m (code s)).getD (code s) = code (B.step m s) := by
      rw [table_code B inj m s]; show _ = code ((B.go m s).getD s); cases B.go m s <;> rfl
    have e2 : (table B' code' m (code' t)).getD (code' t) = code' (B'.step m t) := by
      rw [table_code B' inj' m t]; show _ = code' ((B'.go m t).getD t); cases B'.go m t <;> rfl
    have ih := hushSide_record B inj B' inj' w
    show (hushSide _ (code s, code' t) m).bind (follow (hushSide _) w) = none ↔ B.hush m s :: _ ≠ B'.hush m t :: _
    generalize follow (hushSide _) w = F at ih ⊢
    unfold hushSide
    simp only [e1, e2, Hidden.hush]
    by_cases h : B.see (B.step m s) = B'.see (B'.step m t)
    · rw [if_pos ((looks_code B inj B' inj' _ _).2 h), Option.some_bind, ih]
      simp [h]
    · rw [if_neg (fun c => h ((looks_code B inj B' inj' _ _).1 c))]
      simp [h]

theorem table_paired {B : Hidden S (Fin d) O} (h : Paired B) {code : S → Fin N}
    (inj : ∀ a b, code a = code b → a = b) : TablePaired (table B code) := by
  obtain ⟨back, bi, h⟩ := h
  refine ⟨back, bi, fun m a b e => ?_⟩
  obtain ⟨s, t, rfl, rfl, g⟩ := table_some B inj e
  rw [table_code B inj, h _ _ _ g]; rfl

theorem table_own {B : Hidden S (Fin d) O} (h : OwnInverse B) {code : S → Fin N}
    (inj : ∀ a b, code a = code b → a = b) (m : Fin d) (a b : Fin N) (e : table B code m a = some b) :
    table B code m b = some a := by
  obtain ⟨s, t, rfl, rfl, g⟩ := table_some B inj e
  rw [table_code B inj, h _ _ _ g]; rfl

/-- The number of side by side systems. -/
theorem listing_side (N d : Nat) : Listing ((Table N d × Table N d) × (Fin N → Fin N → Bool))
    (((N + 1) ^ N) ^ d * ((N + 1) ^ N) ^ d * (2 ^ N) ^ N) :=
  ((((Listing.fin N).option.fun N).fun d).prod (((Listing.fin N).option.fun N).fun d)).prod
    ((Listing.bool.fun N).fun N)

theorem few_side (N d b : Nat) (hb : N + 1 ≤ 2 ^ b) :
    ((N + 1) ^ N) ^ d * ((N + 1) ^ N) ^ d * (2 ^ N) ^ N * (N * N) < 2 ^ (2 * (b * N * d) + N * N + 2 * b + 1) := by
  have h1 : ((N + 1) ^ N) ^ d ≤ 2 ^ (b * N * d) := by
    have h := Nat.pow_le_pow_left hb (N * d)
    rw [← Nat.pow_mul, ← Nat.mul_assoc, Nat.pow_mul] at h; exact h
  have h2 : N * N ≤ 2 ^ (2 * b) := by
    rw [Nat.two_mul, Nat.pow_add]; exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : (2 ^ N) ^ N = 2 ^ (N * N) := by rw [← Nat.pow_mul]
  have h4 : ((N + 1) ^ N) ^ d * ((N + 1) ^ N) ^ d * (2 ^ N) ^ N * (N * N) ≤
      2 ^ (2 * (b * N * d) + N * N + 2 * b) := by
    rw [Nat.pow_add, Nat.pow_add, Nat.two_mul (b * N * d), Nat.pow_add, h3]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (Nat.le_refl _)) h2
  have h5 : 0 < 2 ^ (2 * (b * N * d) + N * N + 2 * b) := Nat.pos_pow_of_pos _ (by decide)
  rw [Nat.pow_succ]; omega

/-- The length of the list for boxes with at most `N` states and `d` pushes, where `N + 1 ≤ 2 ^ b`. -/
def budget (N d b : Nat) : Nat :=
  2 * (N * N * (N * N * d)) * (2 * (b * N * d) + N * N + 2 * b + 1)

/-- **One list works out every reversible box that can be felt.** For all numbers N and d there is
one list of at most `budget N d b` pushes, a polynomial in N and d, so that for any two boxes with
at most N states whose pushes can be taken back: if the list gives the same answers in both, then
the boxes and their states are alike, and no later push will ever show a difference. The list is
the same for all boxes. The player need not know which push takes back which. -/
theorem feel_learns (N d b : Nat) (hb : N + 1 ≤ 2 ^ b) :
    ∃ w : List (Fin d), w.length = budget N d b ∧
      ∀ (O S S' : Type) (B : Hidden S (Fin d) O) (B' : Hidden S' (Fin d) O), AtMost S N → AtMost S' N →
        Paired B → Paired B' → ∀ s t, B.see s = B'.see t →
          record B B.feel w s = record B' B'.feel w t → Alike B s B' t := by
  obtain ⟨w, hw, h⟩ := one_list_for_all side (listing_side N d) ((Listing.fin N).prod (Listing.fin N))
    (Listing.fin d) _ (few_side N d b hb)
  refine ⟨w, hw, ?_⟩
  rintro O S S' B B' ⟨c, inj⟩ ⟨c', inj'⟩ hB hB' s t eq rec
  refine ⟨eq, fun u => Classical.byContradiction fun ne => ?_⟩
  have := h ((table B c, table B' c'), looks B c B' c') (side_tight (table_paired hB inj) (table_paired hB' inj'))
    (c s, c' t) ⟨u, (side_record B inj B' inj' u s t eq).2 ne⟩
  exact (side_record B inj B' inj' w s t eq).1 this rec

/-- After the list the player also knows the present state up to what can ever be noticed. -/
theorem feel_learns_present (N d b : Nat) (hb : N + 1 ≤ 2 ^ b) :
    ∃ w : List (Fin d), w.length = budget N d b ∧
      ∀ (O S S' : Type) (B : Hidden S (Fin d) O) (B' : Hidden S' (Fin d) O), AtMost S N → AtMost S' N →
        Paired B → Paired B' → ∀ s t, B.see s = B'.see t →
          record B B.feel w s = record B' B'.feel w t → Alike B (B.run w s) B' (B'.run w t) := by
  obtain ⟨w, hw, h⟩ := feel_learns N d b hb
  exact ⟨w, hw, fun O S S' B B' a a' p p' s t e r => (h O S S' B B' a a' p p' s t e r).run w⟩

/-- **Silence does no harm when every push takes itself back.** -/
theorem hush_learns_own_inverse (N d b : Nat) (hb : N + 1 ≤ 2 ^ b) :
    ∃ w : List (Fin d), w.length = budget N d b ∧
      ∀ (O S S' : Type) (B : Hidden S (Fin d) O) (B' : Hidden S' (Fin d) O), AtMost S N → AtMost S' N →
        OwnInverse B → OwnInverse B' → ∀ s t, B.see s = B'.see t →
          record B B.hush w s = record B' B'.hush w t → HushAlike B s B' t := by
  obtain ⟨w, hw, h⟩ := one_list_for_all hushSide (listing_side N d) ((Listing.fin N).prod (Listing.fin N))
    (Listing.fin d) _ (few_side N d b hb)
  refine ⟨w, hw, ?_⟩
  rintro O S S' B B' ⟨c, inj⟩ ⟨c', inj'⟩ hB hB' s t eq rec
  refine ⟨eq, fun u => Classical.byContradiction fun ne => ?_⟩
  have := h ((table B c, table B' c'), looks B c B' c') (hushSide_tight (table_own hB inj) (table_own hB' inj'))
    (c s, c' t) ⟨u, (hushSide_record B inj B' inj' u s t).2 ne⟩
  exact (hushSide_record B inj B' inj' w s t).1 this rec

/-! ### Solving needs no feel at all -/

/-- One box until the goal. -/
def alone (i : Table N d × (Fin N → Bool)) (a : Fin N) (m : Fin d) : Option (Fin N) :=
  if i.2 ((i.1 m a).getD a) = true then none else some ((i.1 m a).getD a)

theorem alone_tight {i : Table N d × (Fin N → Bool)} (h : TablePaired i.1) : Tight (alone i) := by
  obtain ⟨b, inj, h⟩ := h
  refine ⟨fun a m => if (i.1 m a).isSome then b m else m, ?_⟩
  intro a m a' m' x e e' slot
  have get : ∀ a m, alone i a m = some x → (i.1 m a).getD a = x := by
    intro a m e; unfold alone at e; split at e
    · exact absurd e (by simp)
    · exact Option.some.inj e
  have g := get _ _ e
  have g' := get _ _ e'
  cases ha : i.1 m a with
  | none =>
    cases ha' : i.1 m' a' with
    | none =>
      simp only [ha, ha', Option.getD_none, Option.isSome_none, Bool.false_eq_true, if_false] at g g' slot
      exact ⟨g.trans g'.symm, slot⟩
    | some y =>
      simp only [ha, ha', Option.getD_none, Option.getD_some, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        if_false, if_true] at g g' slot
      have := h _ _ _ ha'; rw [← slot, g', ← g, ha] at this; exact absurd this (by simp)
  | some y =>
    cases ha' : i.1 m' a' with
    | none =>
      simp only [ha, ha', Option.getD_none, Option.getD_some, Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        if_false, if_true] at g g' slot
      have := h _ _ _ ha; rw [slot, g, ← g', ha'] at this; exact absurd this (by simp)
    | some y' =>
      simp only [ha, ha', Option.getD_some, Option.isSome_some, if_true] at g g' slot
      have hm := inj _ _ slot
      subst hm
      have p := h _ _ _ ha; rw [g, ← g', h _ _ _ ha'] at p
      exact ⟨(Option.some.inj p).symm, rfl⟩

open Classical in
/-- **One list solves every reversible box**, also when blocks are silent: for all N and d there is
one list of `2 N² d (b N d + N + b + 1)` pushes that passes through the goal of every box with at
most N states, from every state from which the goal can be reached. -/
theorem one_list_solves (N d b : Nat) (hb : N + 1 ≤ 2 ^ b) :
    ∃ w : List (Fin d), w.length = 2 * (N * (N * d)) * (b * N * d + N + b + 1) ∧
      ∀ (O S : Type) (B : Hidden S (Fin d) O), AtMost S N → Paired B → ∀ (goal : S → Prop) s,
        (∃ u, goal (B.run u s)) → ∃ u v, w = u ++ v ∧ goal (B.run u s) := by
  have few : ((N + 1) ^ N) ^ d * 2 ^ N * N < 2 ^ (b * N * d + N + b + 1) := by
    have h1 : ((N + 1) ^ N) ^ d ≤ 2 ^ (b * N * d) := by
      have h := Nat.pow_le_pow_left hb (N * d)
      rw [← Nat.pow_mul, ← Nat.mul_assoc, Nat.pow_mul] at h; exact h
    have h4 : ((N + 1) ^ N) ^ d * 2 ^ N * N ≤ 2 ^ (b * N * d + N + b) := by
      rw [Nat.pow_add, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.le_refl _)) (by omega)
    have h5 : 0 < 2 ^ (b * N * d + N + b) := Nat.pos_pow_of_pos _ (by decide)
    rw [Nat.pow_succ]; omega
  obtain ⟨w, hw, h⟩ := one_list_for_all alone
    ((((Listing.fin N).option.fun N).fun d).prod (Listing.bool.fun N)) (Listing.fin N) (Listing.fin d) _ few
  refine ⟨w, hw, ?_⟩
  rintro O S B ⟨c, inj⟩ hB goal s hs
  let i : Table N d × (Fin N → Bool) := (table B c, fun a => decide (∃ x, c x = a ∧ goal x))
  have step : ∀ m x, alone i (c x) m = if goal (B.step m x) then none else some (c (B.step m x)) := by
    intro m x
    have e : (table B c m (c x)).getD (c x) = c (B.step m x) := by
      rw [table_code B inj m x]; show _ = c ((B.go m x).getD x); cases B.go m x <;> rfl
    unfold alone
    show (if decide (∃ y, c y = (table B c m (c x)).getD (c x) ∧ goal y) = true then _ else _) = _
    rw [e]
    have : (∃ y, c y = c (B.step m x) ∧ goal y) ↔ goal (B.step m x) :=
      ⟨fun ⟨y, hy, g⟩ => inj _ _ hy ▸ g, fun g => ⟨_, rfl, g⟩⟩
    simp only [decide_eq_true_eq, this]
  have meet : ∀ (u : List (Fin d)) x, follow (alone i) u (c x) = none → ∃ p q, u = p ++ q ∧ goal (B.run p x) := by
    intro u
    induction u with
    | nil => intro x e; exact absurd e (by simp [follow])
    | cons m u ih =>
      intro x e
      by_cases g : goal (B.step m x)
      · exact ⟨[m], u, rfl, g⟩
      · rw [follow, step, if_neg g] at e
        obtain ⟨p, q, rfl, hp⟩ := ih _ e
        exact ⟨m :: p, q, rfl, hp⟩
  have reach : ∀ (u : List (Fin d)) x, ¬ goal x → goal (B.run u x) → CanExit (alone i) (c x) := by
    intro u
    induction u with
    | nil => intro x n g; exact absurd g n
    | cons m u ih =>
      intro x _ g
      by_cases g' : goal (B.step m x)
      · exact ⟨[m], by rw [follow, step, if_pos g']; rfl⟩
      · obtain ⟨z, hz⟩ := ih _ g' g
        exact ⟨m :: z, by rw [follow, step, if_neg g']; exact hz⟩
  by_cases g : goal s
  · exact ⟨[], w, rfl, g⟩
  · obtain ⟨u, hu⟩ := hs
    exact meet w s (h i (alone_tight (table_paired hB inj)) (c s) (reach u s g hu))

end Tables

/-! ### One-way moves: the staircase where a wrong push drops you to the bottom -/

section Stairs
variable {M : Type} {n : Nat}

open Classical in
/-- Stairs 0 to n. On stair i the push `x i` climbs. Every other push drops to the bottom. The lamp
is at the top. No push is ever blocked. -/
noncomputable def stairs (x : Fin n → M) : Hidden (Fin (n + 1)) M Bool where
  go m s := some (if h : s.val < n then if x ⟨s, h⟩ = m then ⟨s + 1, by omega⟩ else ⟨0, by omega⟩
    else ⟨0, by omega⟩)
  see s := decide (s.val = n)

/-- The lowest stair. -/
def bottom (n : Nat) : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩

open Classical in
/-- On stair `j` the last `j` pushes were the right ones, in order. -/
theorem stairs_past (x : Fin n → M) : ∀ (u : List M), ((stairs x).run u.reverse (bottom n)).val ≤ u.length ∧
    ∀ i (h : i < n), i < ((stairs x).run u.reverse (bottom n)).val →
      u[((stairs x).run u.reverse (bottom n)).val - 1 - i]? = some (x ⟨i, h⟩)
  | [] => ⟨Nat.le_refl _, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
  | m :: u => by
    have ih := stairs_past x u
    rw [List.reverse_cons, run_append]
    generalize (stairs x).run u.reverse (bottom n) = s at ih
    have e : ((stairs x).run [m] s).val = if h : s.val < n then if x ⟨s, h⟩ = m then s.val + 1 else 0 else 0 := by
      show (((stairs x).go m s).getD s).val = _
      simp only [stairs, Option.getD_some]
      split
      · split <;> rfl
      · rfl
    rw [e]
    by_cases h : s.val < n
    · by_cases hx : x ⟨s, h⟩ = m
      · simp only [dif_pos h, if_pos hx]
        refine ⟨by simp only [List.length_cons]; omega, fun i hi lt => ?_⟩
        by_cases hs : i = s.val
        · subst hs
          simp [hx]
        · have h1 : s.val + 1 - 1 - i = (s.val - 1 - i) + 1 := by omega
          rw [h1, List.getElem?_cons_succ]
          exact ih.2 i hi (by omega)
      · simp only [dif_pos h, if_neg hx]
        exact ⟨Nat.zero_le _, fun i _ h => absurd h (Nat.not_lt_zero _)⟩
    · simp only [dif_neg h]
      exact ⟨Nat.zero_le _, fun i _ h => absurd h (Nat.not_lt_zero _)⟩

/-- The pushes of a plan as long as the lamp is dark. -/
def dark : Plan M (Bool × Bool) → List M
  | .stop => []
  | .push m next => m :: dark (next (true, false))

/-- Before the lamp shines a plan is only a list. -/
theorem dark_list (x : Fin n → M) : ∀ (P : Plan M (Bool × Bool)) (s : Fin (n + 1)), s.val ≠ n →
    (P.last (stairs x) (stairs x).feel s).val = n →
    ∃ u v, dark P = u ++ v ∧ u.length ≤ P.cost (stairs x) (stairs x).feel s ∧ ((stairs x).run u s).val = n
  | .stop, s, hs, h => absurd h hs
  | .push m next, s, _, h => by
    by_cases top : ((stairs x).step m s).val = n
    · exact ⟨[m], dark (next (true, false)), rfl, by show 1 ≤ _ + 1; omega, top⟩
    · have f : (stairs x).feel m s = (true, false) := by
        show (((stairs x).go m s).isSome, decide (((stairs x).step m s).val = n)) = _
        rw [decide_eq_false top]; rfl
      have h' : ((next ((stairs x).feel m s)).last (stairs x) (stairs x).feel ((stairs x).step m s)).val = n := h
      rw [f] at h'
      obtain ⟨u, v, e, c, r⟩ := dark_list x (next (true, false)) _ top h'
      refine ⟨m :: u, v, by rw [dark, e]; rfl, ?_, r⟩
      show u.length + 1 ≤ (next ((stairs x).feel m s)).cost (stairs x) (stairs x).feel ((stairs x).step m s) + 1
      rw [f]; omega

/-- **With one-way moves feeling does not help.** There are `d` pushes and a staircase with `n` steps,
so `n + 1` states. Every plan, however clever, that lights the lamp in all of these staircases needs
at least `d ^ n + n - 1` pushes in one of them. -/
theorem stairs_need {d : Nat} (hM : Listing M d) (hd : 0 < d) (P : Plan M (Bool × Bool))
    (wins : ∀ x : Fin n → M, (P.last (stairs x) (stairs x).feel (bottom n)).val = n) :
    ∃ x : Fin n → M, d ^ n + n ≤ P.cost (stairs x) (stairs x).feel (bottom n) + 1 := by
  refine Classical.byContradiction fun no => ?_
  have small : ∀ x : Fin n → M, P.cost (stairs x) (stairs x).feel (bottom n) + 1 < d ^ n + n :=
    fun x => Nat.lt_of_not_le fun h => no ⟨x, h⟩
  obtain ⟨xs, nx, lx, cx⟩ := hM.fun n
  have pos : 0 < d ^ n := Nat.pos_pow_of_pos _ hd
  by_cases hn : n = 0
  · obtain ⟨x, _⟩ : ∃ x, x ∈ xs := by
      cases xs with
      | nil => simp at lx; omega
      | cons x _ => exact ⟨x, by simp⟩
    have := small x
    subst hn
    rw [Nat.pow_zero] at this; omega
  have key : ∀ x : Fin n → M, ∃ u v, dark P = u ++ v ∧
      u.length ≤ P.cost (stairs x) (stairs x).feel (bottom n) ∧ ((stairs x).run u (bottom n)).val = n :=
    fun x => dark_list x P _ (fun h => hn h.symm) (wins x)
  let at' : (Fin n → M) → Nat := fun x => (Classical.choose (key x)).length
  have spec := fun x => Classical.choose_spec (key x)
  have past : ∀ x, n ≤ at' x ∧ ∀ i (h : i < n), (dark P)[at' x - n + i]? = some (x ⟨i, h⟩) := by
    intro x
    obtain ⟨v, e, _, r⟩ := spec x
    have ps := stairs_past x (Classical.choose (key x)).reverse
    rw [List.reverse_reverse, r, List.length_reverse] at ps
    refine ⟨ps.1, fun i h => ?_⟩
    have _hle : n ≤ (Classical.choose (key x)).length := ps.1
    have := ps.2 i h h
    rw [List.getElem?_reverse (by omega)] at this
    rw [e, List.getElem?_append_left (by show (Classical.choose (key x)).length - n + i < _; omega)]
    have e2 : (Classical.choose (key x)).length - 1 - (n - 1 - i) = at' x - n + i := by
      show _ = (Classical.choose (key x)).length - n + i; omega
    rw [e2] at this; exact this
  have len := length_inj (fun x => at' x - n) xs (List.range (d ^ n - 1)) nx
    (by
      intro x _ y _ e
      have hx := past x
      have hy := past y
      have e : at' x - n = at' y - n := e
      funext i
      have h1 := hx.2 i.val i.isLt
      have h2 := hy.2 i.val i.isLt
      rw [e, h2] at h1
      exact (Option.some.inj h1).symm)
    (by
      intro x _
      have h1 := (past x).1
      obtain ⟨v, _, c, _⟩ := spec x
      have := small x
      rw [List.mem_range]
      show at' x - n < _
      have c : at' x ≤ _ := c
      omega)
  rw [lx, List.length_range] at len
  omega

end Stairs

/-! ### Silent blocks: a maze with a hidden switch -/

section Maze

/-- Three pushes. Left and right take each other back. The door push takes itself back. -/
inductive Push where
  | left | right | door
  deriving DecidableEq

inductive Pos where
  | lo | mid | hi
  deriving DecidableEq

/-- The start room, the corridors 0 to n with three places each, and a closet for each of the
corridors 0 to n-1. -/
inductive Place (n : Nat) where
  | start
  | cor (i : Fin (n + 1)) (a : Pos)
  | closet (i : Fin n)

variable {n : Nat}

def toEnd : Bool → Pos
  | true => .hi
  | false => .lo

/-- The doors. The end `x i` of corridor `i` has the door to the middle of the next corridor. The
other end has the door to a closet. -/
def door (x : Fin n → Bool) : Place n → Option (Place n)
  | .start => some (.cor ⟨0, by omega⟩ .mid)
  | .cor i .mid => some (if h : i.val = 0 then .start else
      .cor ⟨i - 1, by omega⟩ (toEnd (x ⟨i - 1, by omega⟩)))
  | .cor i .hi => if h : i.val < n then
      some (if x ⟨i, h⟩ = true then .cor ⟨i + 1, by omega⟩ .mid else .closet ⟨i, h⟩) else none
  | .cor i .lo => if h : i.val < n then
      some (if x ⟨i, h⟩ = false then .cor ⟨i + 1, by omega⟩ .mid else .closet ⟨i, h⟩) else none
  | .closet i => some (.cor ⟨i, by omega⟩ (toEnd (!x i)))

/-- Right sets the switch to `true`, left to `false`. If the switch is already there, the push is
blocked. With `turned` the two are exchanged. -/
def flip (turned : Bool) (m : Push) (r : Bool) : Option Bool :=
  match m with
  | .right => if r = turned then some (!turned) else none
  | .left => if r = turned then none else some turned
  | .door => none

/-- The maze. A state is a place together with the side of the switch. In the closets right sets the
switch to `true`. In the start room this is so only if `turned` is false. The lamp at the far end of
the last corridor shines if the switch is on `true`. -/
def maze (x : Fin n → Bool) (turned : Bool) : Hidden (Place n × Bool) Push Bool where
  go m s := match m, s.1 with
    | .door, p => (door x p).map fun q => (q, s.2)
    | m, .start => (flip turned m s.2).map fun r => (.start, r)
    | m, .closet i => (flip false m s.2).map fun r => (.closet i, r)
    | .right, .cor i .lo => some (.cor i .mid, s.2)
    | .right, .cor i .mid => some (.cor i .hi, s.2)
    | .left, .cor i .hi => some (.cor i .mid, s.2)
    | .left, .cor i .mid => some (.cor i .lo, s.2)
    | _, _ => none
  see s := match s.1 with
    | .cor i .hi => decide (i.val = n) && s.2
    | _ => false

/-- Left and right take each other back. -/
def opposite : Push → Push
  | .left => .right | .right => .left | .door => .door

theorem door_back (x : Fin n → Bool) (p q : Place n) (h : door x p = some q) : door x q = some p := by
  cases p with
  | start =>
    simp only [door, Option.some.injEq] at h; subst h; simp [door]
  | closet i =>
    simp only [door, Option.some.injEq] at h; subst h
    cases hx : x i <;> simp [door, toEnd, hx]
  | cor i a =>
    have hi := i.isLt
    cases a with
    | mid =>
      by_cases h0 : i.val = 0
      · simp only [door, dif_pos h0, Option.some.injEq] at h; subst h
        simp only [door, Option.some.injEq, Place.cor.injEq, and_true]; exact Fin.ext h0.symm
      · simp only [door, dif_neg h0, Option.some.injEq] at h; subst h
        have h1 : i.val - 1 < n := by omega
        have h2 : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by show i.val - 1 + 1 = i.val; omega)
        cases hx : x ⟨i.val - 1, by omega⟩ <;> simp [door, toEnd, hx, h1, h2]
    | hi =>
      by_cases h0 : i.val < n
      · cases hx : x ⟨i, h0⟩ <;> simp only [door, dif_pos h0, hx, Option.some.injEq, if_true, if_false, Bool.false_eq_true] at h <;>
          subst h <;> simp [door, toEnd, hx]
      · simp [door, h0] at h
    | lo =>
      by_cases h0 : i.val < n
      · cases hx : x ⟨i, h0⟩ <;> simp only [door, dif_pos h0, hx, Option.some.injEq, if_true, if_false, Bool.true_eq_false] at h <;>
          subst h <;> simp [door, toEnd, hx]
      · simp [door, h0] at h

theorem flip_back (t : Bool) (m : Push) (r q : Bool) (h : flip t m r = some q) : flip t (opposite m) q = some r := by
  cases t <;> cases m <;> cases r <;> cases q <;> simp_all [flip, opposite]

/-- The maze is reversible. -/
theorem maze_paired (x : Fin n → Bool) (turned : Bool) : Paired (maze x turned) := by
  refine ⟨opposite, by intro a b; cases a <;> cases b <;> simp [opposite], ?_⟩
  rintro m ⟨p, r⟩ ⟨q, r'⟩ h
  cases m with
  | door =>
    simp only [maze, Option.map_eq_some', Prod.mk.injEq] at h
    obtain ⟨a, ha, rfl, rfl⟩ := h
    simp only [maze, opposite, Option.map_eq_some', Prod.mk.injEq]
    exact ⟨_, door_back x _ _ ha, by simp⟩
  | left =>
    cases p with
    | start =>
      simp only [maze, Option.map_eq_some', Prod.mk.injEq] at h
      obtain ⟨a, ha, rfl, rfl⟩ := h
      simp only [maze, opposite, Option.map_eq_some', Prod.mk.injEq]
      exact ⟨_, flip_back _ _ _ _ ha, by simp⟩
    | closet i =>
      simp only [maze, Option.map_eq_some', Prod.mk.injEq] at h
      obtain ⟨a, ha, rfl, rfl⟩ := h
      simp only [maze, opposite, Option.map_eq_some', Prod.mk.injEq]
      exact ⟨_, flip_back _ _ _ _ ha, by simp⟩
    | cor i a => cases a <;> simp [maze] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [maze, opposite]
  | right =>
    cases p with
    | start =>
      simp only [maze, Option.map_eq_some', Prod.mk.injEq] at h
      obtain ⟨a, ha, rfl, rfl⟩ := h
      simp only [maze, opposite, Option.map_eq_some', Prod.mk.injEq]
      exact ⟨_, flip_back _ _ _ _ ha, by simp⟩
    | closet i =>
      simp only [maze, Option.map_eq_some', Prod.mk.injEq] at h
      obtain ⟨a, ha, rfl, rfl⟩ := h
      simp only [maze, opposite, Option.map_eq_some', Prod.mk.injEq]
      exact ⟨_, flip_back _ _ _ _ ha, by simp⟩
    | cor i a => cases a <;> simp [maze] at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [maze, opposite]

def pos : Pos → Nat
  | .lo => 0 | .mid => 1 | .hi => 2

/-- The maze has at most `8 n + 8` states. -/
theorem maze_size (n : Nat) : AtMost (Place n × Bool) (8 * n + 8) := by
  let num : Place n → Nat := fun p => match p with
    | .start => 0 | .closet i => 1 + i.val | .cor i a => 1 + n + 3 * i.val + pos a
  have pb : ∀ a, pos a < 3 := by intro a; cases a <;> decide
  have pi : ∀ a b, pos a = pos b → a = b := by intro a b; cases a <;> cases b <;> simp [pos]
  have nb : ∀ p, num p < 4 * n + 4 := by
    intro p; cases p with
    | start => show 0 < _; omega
    | closet i => show 1 + i.val < _; omega
    | cor i a => have := pb a; show 1 + n + 3 * i.val + pos a < _; omega
  have ni : ∀ p q, num p = num q → p = q := by
    intro p q h
    cases p with
    | start =>
      cases q with
      | start => rfl
      | closet j => have h : 0 = 1 + j.val := h; omega
      | cor j b => have h : 0 = 1 + n + 3 * j.val + pos b := h; omega
    | closet i =>
      cases q with
      | start => have h : 1 + i.val = 0 := h; omega
      | closet j => have h : 1 + i.val = 1 + j.val := h; exact congrArg _ (Fin.ext (by omega))
      | cor j b => have h : 1 + i.val = 1 + n + 3 * j.val + pos b := h; omega
    | cor i a =>
      cases q with
      | start => have h : 1 + n + 3 * i.val + pos a = 0 := h; omega
      | closet j => have h : 1 + n + 3 * i.val + pos a = 1 + j.val := h; omega
      | cor j b =>
        have h : 1 + n + 3 * i.val + pos a = 1 + n + 3 * j.val + pos b := h
        have := pb a; have := pb b
        have e1 : i = j := Fin.ext (by omega)
        subst e1
        rw [pi a b (by omega)]
  refine ⟨fun s => ⟨2 * num s.1 + s.2.toNat, by
    have := nb s.1; have : s.2.toNat ≤ 1 := by cases s.2 <;> decide
    omega⟩, ?_⟩
  rintro ⟨p, r⟩ ⟨q, t⟩ h
  have h : 2 * num p + r.toNat = 2 * num q + t.toNat := congrArg Fin.val h
  have h1 : r.toNat ≤ 1 := by cases r <;> decide
  have h2 : t.toNat ≤ 1 := by cases t <;> decide
  have e1 := ni p q (by omega)
  have e2 : r.toNat = t.toNat := by omega
  subst e1
  cases r <;> cases t <;> first | rfl | exact absurd e2 (by decide)

/-! #### What a list can show in the maze -/

/-- The place after a push. It does not depend on the switch. -/
def move (x : Fin n → Bool) (m : Push) (p : Place n) : Place n :=
  match m, p with
  | .door, p => (door x p).getD p
  | .right, .cor i .lo => .cor i .mid
  | .right, .cor i .mid => .cor i .hi
  | .left, .cor i .hi => .cor i .mid
  | .left, .cor i .mid => .cor i .lo
  | _, p => p

/-- The switch after a push. -/
def turn (turned : Bool) (m : Push) (p : Place n) (r : Bool) : Bool :=
  match p with
  | .start => (flip turned m r).getD r
  | .closet _ => (flip false m r).getD r
  | .cor _ _ => r

theorem maze_step (x : Fin n → Bool) (t : Bool) (m : Push) (p : Place n) (r : Bool) :
    (maze x t).step m (p, r) = (move x m p, turn t m p r) := by
  cases m with
  | door =>
    have : turn t Push.door p r = r := by cases p <;> rfl
    rw [this]
    have g : (maze x t).go .door (p, r) = (door x p).map fun q => (q, r) := by cases p <;> rfl
    show ((maze x t).go .door (p, r)).getD (p, r) = ((door x p).getD p, r)
    rw [g]; cases door x p <;> rfl
  | left =>
    cases p with
    | start => show ((flip t Push.left r).map fun r => (Place.start, r)).getD _ = (_, (flip t Push.left r).getD r)
               cases flip t Push.left r <;> rfl
    | closet i => show ((flip false Push.left r).map fun r => (Place.closet i, r)).getD _ = (_, (flip false Push.left r).getD r)
                  cases flip false Push.left r <;> rfl
    | cor i a => cases a <;> rfl
  | right =>
    cases p with
    | start => show ((flip t Push.right r).map fun r => (Place.start, r)).getD _ = (_, (flip t Push.right r).getD r)
               cases flip t Push.right r <;> rfl
    | closet i => show ((flip false Push.right r).map fun r => (Place.closet i, r)).getD _ = (_, (flip false Push.right r).getD r)
                  cases flip false Push.right r <;> rfl
    | cor i a => cases a <;> rfl

def Lamp (p : Place n) : Prop := p = .cor ⟨n, by omega⟩ .hi

/-- A push of left or right in a closet. It sets the switch to the same side in both mazes. -/
def Spoils (m : Push) : Place n → Prop
  | .closet _ => m ≠ .door
  | _ => False

/-- The list reaches the lamp and does not touch the switch of a closet on the way. -/
def Clean (x : Fin n → Bool) : List Push → Place n → Prop
  | [], p => Lamp p
  | m :: w, p => Lamp p ∨ (¬ Spoils m p ∧ Clean x w (move x m p))

def level : Place n → Nat
  | .start => 0
  | .cor i _ => i
  | .closet i => i + 1

/-- The walks of two mazes whose doors first differ in corridor `j`: in the same place up to
corridor `j`, or one of them in the next corridor while the other is in the closet. -/
def Twin (j : Fin n) (p q : Place n) : Prop :=
  (p = q ∧ level p ≤ j.val) ∨
  (p = .cor ⟨j + 1, by omega⟩ .mid ∧ q = .closet j) ∨ (p = .closet j ∧ q = .cor ⟨j + 1, by omega⟩ .mid)

theorem Twin.dark {j : Fin n} {p q : Place n} (h : Twin j p q) : ¬ Lamp p ∧ ¬ Lamp q := by
  have hj := j.isLt
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have : ¬ Lamp p := by intro e; rw [e] at h; exact absurd h (by show ¬ n ≤ j.val; omega)
    exact ⟨this, this⟩
  · constructor <;> intro e <;> simp [Lamp] at e
  · constructor <;> intro e <;> simp [Lamp] at e

theorem Twin.move {x y : Fin n → Bool} {j : Fin n} (before : ∀ i : Fin n, i.val < j.val → x i = y i)
    (differ : x j ≠ y j) {p q : Place n} (h : Twin j p q) (m : Push) (hp : ¬ Spoils m p) (hq : ¬ Spoils m q) :
    Twin j (move x m p) (move y m q) := by
  have hj := j.isLt
  have neg : (!x j) = y j := by cases hx : x j <;> cases hy : y j <;> simp_all
  have neg' : (!y j) = x j := by cases hx : x j <;> cases hy : y j <;> simp_all
  rcases h with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases p with
    | start => cases m <;> exact Or.inl ⟨rfl, Nat.zero_le _⟩
    | closet i =>
      have h : i.val + 1 ≤ j.val := h
      cases m with
      | door =>
        have e := before i (by omega)
        refine Or.inl ⟨?_, ?_⟩
        · show Place.cor _ (toEnd (!x i)) = Place.cor _ (toEnd (!y i)); rw [e]
        · show i.val ≤ j.val; omega
      | left => exact absurd (show Push.left ≠ .door by decide) hp
      | right => exact absurd (show Push.right ≠ .door by decide) hp
    | cor i a =>
      have h : i.val ≤ j.val := h
      cases m with
      | left => cases a <;> exact Or.inl ⟨rfl, h⟩
      | right => cases a <;> exact Or.inl ⟨rfl, h⟩
      | door =>
        have hin : i.val < n := by omega
        cases a with
        | mid =>
          by_cases h0 : i.val = 0
          · refine Or.inl ⟨by simp [LearnLayout.move, door, h0], by simp [LearnLayout.move, door, h0, level]⟩
          · have e := before ⟨i.val - 1, by omega⟩ (by show i.val - 1 < _; omega)
            refine Or.inl ⟨by simp [LearnLayout.move, door, h0, e], ?_⟩
            simp only [LearnLayout.move, door, dif_neg h0, Option.getD_some, level]; omega
        | hi =>
          by_cases hij : i.val < j.val
          · have e := before ⟨i.val, hin⟩ hij
            refine Or.inl ⟨by simp only [LearnLayout.move, door, dif_pos hin, e], ?_⟩
            simp only [LearnLayout.move, door, dif_pos hin, Option.getD_some]
            split <;> (simp only [level]; omega)
          · have ij : (⟨i.val, hin⟩ : Fin n) = j := Fin.ext (by show i.val = _; omega)
            have iv : i.val = j.val := by omega
            simp only [LearnLayout.move, door, dif_pos hin, Option.getD_some, ij]
            cases hx : x j <;> cases hy : y j <;> simp_all [Twin]
        | lo =>
          by_cases hij : i.val < j.val
          · have e := before ⟨i.val, hin⟩ hij
            refine Or.inl ⟨by simp only [LearnLayout.move, door, dif_pos hin, e], ?_⟩
            simp only [LearnLayout.move, door, dif_pos hin, Option.getD_some]
            split <;> (simp only [level]; omega)
          · have ij : (⟨i.val, hin⟩ : Fin n) = j := Fin.ext (by show i.val = _; omega)
            have iv : i.val = j.val := by omega
            simp only [LearnLayout.move, door, dif_pos hin, Option.getD_some, ij]
            cases hx : x j <;> cases hy : y j <;> simp_all [Twin]
  · cases m with
    | left => exact absurd (show Push.left ≠ .door by decide) hq
    | right => exact absurd (show Push.right ≠ .door by decide) hq
    | door =>
      refine Or.inl ⟨?_, ?_⟩
      · simp [LearnLayout.move, door, neg']
      · simp [LearnLayout.move, door, level]
  · cases m with
    | left => exact absurd (show Push.left ≠ .door by decide) hp
    | right => exact absurd (show Push.right ≠ .door by decide) hp
    | door =>
      refine Or.inl ⟨?_, ?_⟩
      · simp [LearnLayout.move, door, neg]
      · simp [LearnLayout.move, door, level]

theorem twin_clean {x y : Fin n → Bool} {j : Fin n} (before : ∀ i : Fin n, i.val < j.val → x i = y i)
    (differ : x j ≠ y j) : ∀ (w : List Push) (p q : Place n), Twin j p q → Clean x w p → Clean y w q → False
  | [], _, _, h, cp, _ => h.dark.1 cp
  | m :: w, p, q, h, cp, cq => by
    rcases cp with cp | ⟨sp, cp⟩
    · exact h.dark.1 cp
    rcases cq with cq | ⟨sq, cq⟩
    · exact h.dark.2 cq
    exact twin_clean before differ w _ _ (h.move before differ m sp sq) cp cq

/-- **A list of pushes that starts in the start room is clean for at most one choice of the doors.** -/
theorem clean_unique {x y : Fin n → Bool} (w : List Push) (hx : Clean x w .start) (hy : Clean y w .start) :
    x = y := by
  refine Classical.byContradiction fun ne => ?_
  have least : ∀ k : Nat, (∀ i : Fin n, i.val < k → x i = y i) ∨
      ∃ j : Fin n, (∀ i : Fin n, i.val < j.val → x i = y i) ∧ x j ≠ y j := by
    intro k
    induction k with
    | zero => exact Or.inl fun i h => absurd h (Nat.not_lt_zero _)
    | succ k ih =>
      rcases ih with ih | ih
      · by_cases hk : k < n
        · by_cases e : x ⟨k, hk⟩ = y ⟨k, hk⟩
          · refine Or.inl fun i h => ?_
            by_cases hi : i.val = k
            · have : i = ⟨k, hk⟩ := Fin.ext hi
              rw [this]; exact e
            · exact ih i (by omega)
          · exact Or.inr ⟨⟨k, hk⟩, ih, e⟩
        · exact Or.inl fun i _ => ih i (by have := i.isLt; omega)
      · exact Or.inr ih
  rcases least n with h | ⟨j, before, differ⟩
  · exact ne (funext fun i => h i i.isLt)
  · exact twin_clean before differ w _ _ (Or.inl ⟨rfl, Nat.zero_le _⟩) hx hy

theorem see_dark (x : Fin n → Bool) (t t' : Bool) (p : Place n) (r r' : Bool)
    (h : (maze x t).see (p, r) ≠ (maze x t').see (p, r')) : Lamp p ∧ r ≠ r' := by
  cases p with
  | start => exact absurd rfl h
  | closet i => exact absurd rfl h
  | cor i a =>
    cases a with
    | lo => exact absurd rfl h
    | mid => exact absurd rfl h
    | hi =>
      have h : (decide (i.val = n) && r) ≠ (decide (i.val = n) && r') := h
      by_cases e : i.val = n
      · refine ⟨?_, fun hr => h (by rw [hr])⟩
        show Place.cor i Pos.hi = Place.cor _ Pos.hi
        congr 1; exact Fin.ext e
      · rw [decide_eq_false e] at h; exact absurd rfl h

/-- The two mazes can show a difference only after a clean way that begins at the start. -/
theorem clean_needed (x : Fin n → Bool) : ∀ (w : List Push) (p : Place n) (r r' : Bool),
    record (maze x false) (maze x false).hush w (p, r) ≠ record (maze x true) (maze x true).hush w (p, r') →
    (r ≠ r' ∧ Clean x w p) ∨ ∃ i, i < w.length ∧ Clean x (w.drop (i + 1)) .start
  | [], _, _, _, h => absurd rfl h
  | m :: w, p, r, r', h => by
    have s1 := maze_step x false m p r
    have s2 := maze_step x true m p r'
    have h : (maze x false).see ((maze x false).step m (p, r)) :: record _ _ w ((maze x false).step m (p, r)) ≠
        (maze x true).see ((maze x true).step m (p, r')) :: record _ _ w ((maze x true).step m (p, r')) := h
    rw [s1, s2] at h
    have later : (turn false m p r ≠ turn true m p r' ∧ Clean x w (move x m p)) ∨
        ∃ i, i < w.length ∧ Clean x (w.drop (i + 1)) .start := by
      by_cases e : (maze x false).see (move x m p, turn false m p r) = (maze x true).see (move x m p, turn true m p r')
      · rw [e] at h
        exact clean_needed x w _ _ _ fun e' => h (by rw [e'])
      · have := see_dark x _ _ _ _ _ e
        refine Or.inl ⟨this.2, ?_⟩
        cases w with
        | nil => exact this.1
        | cons _ _ => exact Or.inl this.1
    rcases later with ⟨ne, cl⟩ | ⟨i, hi, cl⟩
    · cases p with
      | start =>
        cases m with
        | door => exact Or.inl ⟨ne, Or.inr ⟨fun h => h, cl⟩⟩
        | left => exact Or.inr ⟨0, by simp, cl⟩
        | right => exact Or.inr ⟨0, by simp, cl⟩
      | closet i =>
        cases m with
        | door => exact Or.inl ⟨ne, Or.inr ⟨fun h => h rfl, cl⟩⟩
        | left => exact absurd (by cases r <;> cases r' <;> rfl) ne
        | right => exact absurd (by cases r <;> cases r' <;> rfl) ne
      | cor i a => exact Or.inl ⟨ne, Or.inr ⟨fun h => h, cl⟩⟩
    · exact Or.inr ⟨i + 1, by simp only [List.length_cons]; omega, cl⟩

/-- From corridor `n - k` with different switches `2 k + 1` pushes show the difference. -/
theorem way_on (x : Fin n → Bool) (r r' : Bool) (ne : r ≠ r') : ∀ (k : Nat) (i : Fin (n + 1)), i.val + k = n →
    ∃ w : List Push, w.length = 2 * k + 1 ∧
      record (maze x false) (maze x false).hush w (.cor i .mid, r) ≠
        record (maze x true) (maze x true).hush w (.cor i .mid, r')
  | 0, i, h => by
    refine ⟨[.right], rfl, fun e => ne ?_⟩
    have e : [decide (i.val = n) && r] = [decide (i.val = n) && r'] := e
    have hi : i.val = n := by omega
    simpa [hi] using e
  | k + 1, i, h => by
    have hin : i.val < n := by omega
    obtain ⟨w, hw, hne⟩ := way_on x r r' ne k ⟨i + 1, by omega⟩ (by show i.val + 1 + k = n; omega)
    cases hx : x ⟨i, hin⟩ with
    | true =>
      refine ⟨.right :: .door :: w, by simp [hw]; omega, fun e => hne ?_⟩
      have e := (List.cons.inj (List.cons.inj e).2).2
      have g : ∀ t q, (maze x t).step .door ((maze x t).step .right (.cor i .mid, q)) = (.cor ⟨i + 1, by omega⟩ .mid, q) := by
        intro t q; rw [maze_step, maze_step]; simp [move, turn, door, hin, hx]
      rw [g, g] at e; exact e
    | false =>
      refine ⟨.left :: .door :: w, by simp [hw]; omega, fun e => hne ?_⟩
      have e := (List.cons.inj (List.cons.inj e).2).2
      have g : ∀ t q, (maze x t).step .door ((maze x t).step .left (.cor i .mid, q)) = (.cor ⟨i + 1, by omega⟩ .mid, q) := by
        intro t q; rw [maze_step, maze_step]; simp [move, turn, door, hin, hx]
      rw [g, g] at e; exact e

/-- For known doors `2 n + 3` pushes tell the two mazes apart, also with silent blocks. -/
theorem short_way (x : Fin n → Bool) (r r' : Bool) : ∃ w : List Push, w.length = 2 * n + 3 ∧
    record (maze x false) (maze x false).hush w (.start, r) ≠
      record (maze x true) (maze x true).hush w (.start, r') := by
  obtain ⟨w, hw, h⟩ := way_on x true false (by decide) n ⟨0, by omega⟩ (by show 0 + n = n; omega)
  refine ⟨.right :: .door :: w, by simp [hw], fun e => h ?_⟩
  have e := (List.cons.inj (List.cons.inj e).2).2
  cases r <;> cases r' <;> exact e

/-- With feel the first push to the right already tells them apart. -/
theorem one_push_with_feel (x : Fin n → Bool) :
    record (maze x false) (maze x false).feel [.right] (.start, false) ≠
      record (maze x true) (maze x true).feel [.right] (.start, false) := by
  intro e
  have h : true = false := (Prod.mk.inj (List.cons.inj e).1).1
  exact absurd h (by decide)

/-- **Silent blocks can cost an exponential.** A list with fewer than `2 ^ n` pushes leaves, for some
choice of the doors, the two mazes with the same answers. -/
theorem silent_list_long (w : List Push) (short : w.length < 2 ^ n) : ∃ x : Fin n → Bool,
    record (maze x false) (maze x false).hush w (.start, false) =
      record (maze x true) (maze x true).hush w (.start, false) := by
  refine Classical.byContradiction fun no => ?_
  have all : ∀ x : Fin n → Bool, ∃ i, i < w.length ∧ Clean x (w.drop (i + 1)) .start := by
    intro x
    rcases clean_needed x w .start false false (fun e => no ⟨x, e⟩) with ⟨h, _⟩ | h
    · exact absurd rfl h
    · exact h
  obtain ⟨xs, nx, lx, _⟩ := Listing.bool.fun n
  have := length_inj (fun x => Classical.choose (all x)) xs (List.range w.length) nx
    (by
      intro x _ y _ e
      have hx := (Classical.choose_spec (all x)).2
      have hy := (Classical.choose_spec (all y)).2
      have e : Classical.choose (all x) = Classical.choose (all y) := e
      rw [e] at hx
      exact clean_unique _ hx hy)
    (fun x _ => List.mem_range.2 (Classical.choose_spec (all x)).1)
  rw [lx, List.length_range] at this
  omega

theorem HushAlike.step {S S' M O : Type} {B : Hidden S M O} {s : S} {B' : Hidden S' M O} {t : S'}
    (h : HushAlike B s B' t) (m : M) : HushAlike B (B.step m s) B' (B'.step m t) := by
  refine ⟨?_, fun w => (List.cons.inj (h.2 (m :: w))).2⟩
  have := h.2 [m]
  simp only [record, List.cons.injEq, and_true] at this
  exact this

/-- The two mazes stay different. From every place the player can walk back to the start and tell
them apart, if he knows the doors. -/
theorem mazes_differ (x : Fin n → Bool) (p : Place n) (r r' : Bool) :
    ¬ HushAlike (maze x false) (p, r) (maze x true) (p, r') := by
  have start : ∀ r r', ¬ HushAlike (maze x false) (.start, r) (maze x true) (.start, r') := by
    intro r r' h
    obtain ⟨u, _, hu⟩ := short_way x r r'
    exact hu (h.2 u)
  have back : ∀ (k : Nat) (i : Fin (n + 1)), i.val = k → ∀ a r r',
      ¬ HushAlike (maze x false) (.cor i a, r) (maze x true) (.cor i a, r') := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have mid : ∀ r r', ¬ HushAlike (maze x false) (.cor i .mid, r) (maze x true) (.cor i .mid, r') := by
        intro r r' h
        have h := h.step .door
        rw [maze_step, maze_step] at h
        simp only [move, door, dif_pos hi, Option.getD_some] at h
        exact start _ _ h
      intro a r r' h
      cases a with
      | mid => exact mid _ _ h
      | hi => have h := h.step .left; rw [maze_step, maze_step] at h; exact mid _ _ h
      | lo => have h := h.step .right; rw [maze_step, maze_step] at h; exact mid _ _ h
    | succ k ih =>
      intro i hi
      have mid : ∀ r r', ¬ HushAlike (maze x false) (.cor i .mid, r) (maze x true) (.cor i .mid, r') := by
        intro r r' h
        have h := h.step .door
        rw [maze_step, maze_step] at h
        have h0 : i.val ≠ 0 := by omega
        simp only [move, door, dif_neg h0, Option.getD_some] at h
        exact ih _ (by show i.val - 1 = k; omega) _ _ _ h
      intro a r r' h
      cases a with
      | mid => exact mid _ _ h
      | hi => have h := h.step .left; rw [maze_step, maze_step] at h; exact mid _ _ h
      | lo => have h := h.step .right; rw [maze_step, maze_step] at h; exact mid _ _ h
  intro h
  cases p with
  | start => exact start _ _ h
  | cor i a => exact back i.val i rfl a _ _ h
  | closet i =>
    have h := h.step .door
    rw [maze_step, maze_step] at h
    simp only [move, door, Option.getD_some] at h
    exact back i.val _ rfl _ _ _ h

theorem same_place (x : Fin n → Bool) : ∀ (w : List Push) (p : Place n) (r r' : Bool),
    ((maze x false).run w (p, r)).1 = ((maze x true).run w (p, r')).1
  | [], _, _, _ => rfl
  | m :: w, p, r, r' => by
    show ((maze x false).run w ((maze x false).step m (p, r))).1 = ((maze x true).run w ((maze x true).step m (p, r'))).1
    rw [maze_step, maze_step]
    exact same_place x w _ _ _

/-- The same as a statement about all boxes. Suppose that a list works out all reversible boxes with
at most `8 n + 8` states and these three pushes, with silent blocks: whenever the answers in two
boxes agree, the boxes and their present states are alike. Then it has at least `2 ^ n` pushes. -/
theorem silent_learning_long (w : List Push)
    (learns : ∀ (S : Type) (B B' : Hidden S Push Bool), AtMost S (8 * n + 8) → Paired B → Paired B' →
      ∀ s, B.see s = B'.see s → record B B.hush w s = record B' B'.hush w s →
        HushAlike B (B.run w s) B' (B'.run w s)) :
    2 ^ n ≤ w.length := by
  refine Nat.le_of_not_lt fun short => ?_
  obtain ⟨x, e⟩ := silent_list_long w short
  have := learns _ _ _ (maze_size n) (maze_paired x false) (maze_paired x true) (.start, false) rfl e
  have sp := same_place x w .start false false
  generalize (maze x false).run w (.start, false) = a at this sp
  generalize (maze x true).run w (.start, false) = b at this sp
  obtain ⟨p, r⟩ := a
  obtain ⟨q, r'⟩ := b
  have sp : p = q := sp
  subst sp
  exact mazes_differ x p r r' this

end Maze

end LearnLayout

#print axioms LearnLayout.one_list_for_all
#print axioms LearnLayout.feel_learns
#print axioms LearnLayout.feel_learns_present
#print axioms LearnLayout.hush_learns_own_inverse
#print axioms LearnLayout.one_list_solves
#print axioms LearnLayout.stairs_need
#print axioms LearnLayout.silent_list_long
#print axioms LearnLayout.short_way
#print axioms LearnLayout.silent_learning_long
