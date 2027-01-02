-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import Lean
/-!
Which rank profiles come from chain partitions? research/spaces/profile_lifting.md.

A nonempty set of labels 0, ..., n-1 is coded by the number whose binary digits mark its
labels. A partition splits all nonempty sets into chains under strict inclusion. The
profile of a chain is the list of the sizes of its sets. At minimum width there are as
many chains as sets of the middle size.

`lift_iff`: for at most five labels a list of profiles belongs to such a partition exactly
when it has the right length and the right number of entries at every size.

`no_lift`: in a ten-element order with the same symmetry between its levels the counting
conditions do not suffice. Uniform averaging over chains of one profile therefore cannot prove
that profiles always lift.
-/
namespace RankLift

/-- Number of labels in the coded set. -/
def card (n x : Nat) : Nat := ((List.range n).filter fun i => x.testBit i).length

/-- x is a proper subset of y. -/
def Inside (x y : Nat) : Prop := x &&& y = x ∧ x ≠ y

instance (x y : Nat) : Decidable (Inside x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- Binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

/-- The lists in cs are chains, and together they contain every nonempty set exactly once. -/
structure Partition (n : Nat) (cs : List (List Nat)) : Prop where
  nested : ∀ c ∈ cs, c.Pairwise Inside
  once : cs.join.Perm (List.range' 1 (2^n-1))

/-- Sizes of the sets of a chain. -/
def profile (n : Nat) (c : List Nat) : List Nat := c.map (card n)

/-- The counting conditions on a list of profiles at minimum width. -/
structure Counts (n : Nat) (ps : List (List Nat)) : Prop where
  ranks : ∀ p ∈ ps, p.Pairwise (· < ·) ∧ ∀ r ∈ p, 1 ≤ r ∧ r ≤ n
  width : ps.length = choose n (n/2)
  each : ∀ r, 1 ≤ r → r ≤ n → ps.countP (fun p => p.contains r) = choose n r

theorem and_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem any_false {α : Type} {p : α → Bool} {l : List α} (h : ∀ x ∈ l, p x = true → False) :
    l.any p = false := by
  cases e : l.any p with
  | false => rfl
  | true => obtain ⟨x, hx, w⟩ := List.any_eq_true.1 e; exact (h x hx w).elim

/-! ## All solutions of the counting conditions -/

/-- All ways to keep some entries of a list in order. -/
def subs : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => subs l ++ (subs l).map (a :: ·)

theorem nil_subs (l : List Nat) : [] ∈ subs l := by
  induction l with
  | nil => exact List.mem_singleton.2 rfl
  | cons a l ih => exact List.mem_append.2 (.inl ih)

theorem mem_subs : ∀ (k a : Nat) (p : List Nat), p.Pairwise (· < ·) → (∀ r ∈ p, a ≤ r ∧ r < a+k) →
    p ∈ subs (List.range' a k)
  | 0, a, p, _, h => by
    cases p with
    | nil => exact nil_subs _
    | cons b t => have := h b (List.mem_cons_self _ _); omega
  | k+1, a, p, s, h => by
    cases p with
    | nil => exact nil_subs _
    | cons b t =>
      have hb := h b (List.mem_cons_self _ _)
      have s' := List.pairwise_cons.1 s
      rw [List.range'_succ]
      by_cases e : b = a
      · subst e
        refine List.mem_append.2 (.inr (List.mem_map.2 ⟨t, mem_subs k (b+1) t s'.2 ?_, rfl⟩))
        intro r hr
        have := h r (List.mem_cons_of_mem _ hr); have := s'.1 r hr; omega
      · refine List.mem_append.2 (.inl (mem_subs k (a+1) (b :: t) s ?_))
        intro r hr
        have := h r hr
        rcases List.mem_cons.1 hr with rfl | hr
        · omega
        · have := s'.1 r hr; omega

/-- Run a test on every multiset of the listed types with the given length and the given number
of entries at every rank in rs. -/
def All (rs : List Nat) (test : List (List Nat) → Bool) :
    List (List Nat) → Nat → (Nat → Nat) → List (List Nat) → Bool
  | [], left, need, acc => left != 0 || rs.any (fun r => need r != 0) || test acc
  | t :: ts, left, need, acc => (List.range (left+1)).all fun k =>
      (rs.any fun r => t.contains r && decide (need r < k)) ||
      All rs test ts (left-k) (fun r => if t.contains r then need r - k else need r)
        (List.replicate k t ++ acc)

theorem countP_split (p : List Nat → Bool) (t : List Nat) (ps : List (List Nat)) :
    ps.countP p = (if p t then ps.count t else 0) + (ps.filter (· != t)).countP p := by
  induction ps with
  | nil => simp
  | cons a l ih =>
    by_cases e : a = t
    · subst e
      cases h : p a <;> simp_all <;> omega
    · cases h : p t <;> cases h' : p a <;> simp_all [List.filter_cons, List.countP_cons, List.count_cons] <;> omega

theorem perm_split (t : List Nat) (ps : List (List Nat)) :
    (List.replicate (ps.count t) t ++ ps.filter (· != t)).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons a l ih =>
    by_cases e : a = t
    · subst e
      simpa [List.replicate_succ] using ih
    · have e' : (a != t) = true := by simpa using e
      have e'' : (a == t) = false := by simpa using e
      rw [List.filter_cons, if_pos e', List.count_cons, e'', if_neg (by decide), Nat.add_zero]
      exact List.perm_middle.trans (.cons a ih)

theorem all_sound (rs : List Nat) (test : List (List Nat) → Bool) :
    ∀ (ts : List (List Nat)) (left : Nat) (need : Nat → Nat) (acc ps : List (List Nat)),
      All rs test ts left need acc = true → (∀ p ∈ ps, p ∈ ts) → ps.length = left →
      (∀ r ∈ rs, ps.countP (fun p => p.contains r) = need r) →
      ∃ q, test q = true ∧ q.Perm (ps ++ acc)
  | [], left, need, acc, ps, h, mem, len, cnt => by
    have e : ps = [] := by
      cases ps with
      | nil => rfl
      | cons a l => exact absurd (mem a (List.mem_cons_self _ _)) (List.not_mem_nil a)
    subst e
    refine ⟨acc, ?_, .refl _⟩
    have a : (left != 0) = false := by simpa using len.symm
    have b : rs.any (fun r => need r != 0) = false := by
      refine any_false fun r hr w => ?_
      have e : need r = 0 := (cnt r hr).symm
      rw [e] at w; exact absurd w (by decide)
    simpa [All, a, b] using h
  | t :: ts, left, need, acc, ps, h, mem, len, cnt => by
    have le : ps.count t ≤ left := len ▸ List.countP_le_length _
    have h1 := List.all_eq_true.1 h (ps.count t) (List.mem_range.2 (Nat.lt_succ_of_le le))
    have g : rs.any (fun r => t.contains r && decide (need r < ps.count t)) = false := by
      refine any_false fun r hr w => ?_
      have w := and_split w
      have := countP_split (fun p => p.contains r) t ps
      have w1 : (fun p : List Nat => p.contains r) t = true := w.1
      rw [if_pos w1, cnt r hr] at this
      have := of_decide_eq_true w.2
      omega
    rw [g, Bool.false_or] at h1
    have lensplit := (perm_split t ps).length_eq
    rw [List.length_append, List.length_replicate] at lensplit
    obtain ⟨q, hq, pq⟩ := all_sound rs test ts _ _ _ (ps.filter (· != t)) h1
      (by
        intro p hp
        have := List.mem_filter.1 hp
        rcases List.mem_cons.1 (mem p this.1) with e | e
        · exact absurd e (by simpa using this.2)
        · exact e)
      (by omega)
      (by
        intro r hr
        have := countP_split (fun p => p.contains r) t ps
        rw [cnt r hr] at this
        by_cases w : t.contains r = true
        · have w1 : (fun p : List Nat => p.contains r) t = true := w
          rw [if_pos w1] at this; rw [if_pos w]; omega
        · have w1 : ¬ (fun p : List Nat => p.contains r) t = true := w
          rw [if_neg w1] at this; rw [if_neg w]; omega)
    refine ⟨q, hq, pq.trans ?_⟩
    rw [← List.append_assoc]
    exact ((List.perm_append_comm.trans (perm_split t ps))).append_right acc

/-! ## Checked tables -/

open Lean Elab Tactic in
/-- Close a goal `b = true` by `Eq.refl true`. The kernel evaluates the closed test b when it
checks the theorem, and it rejects the proof if the value is not true. -/
elab "evaluate" : tactic => do
  (← getMainGoal).assign (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

/-- Test that the listed chains form a partition. -/
def okay (n : Nat) (cs : List (List Nat)) : Bool :=
  cs.all (fun c => decide (c.Pairwise Inside)) && decide (cs.join.Perm (List.range' 1 (2^n-1)))

theorem okay_sound {n : Nat} {cs : List (List Nat)} (h : okay n cs = true) : Partition n cs := by
  have h := and_split h
  exact ⟨fun c hc => of_decide_eq_true (List.all_eq_true.1 h.1 c hc), of_decide_eq_true h.2⟩

/-- Every solution of the counting conditions is the profile list of some partition in the table. -/
def complete (n : Nat) (table : List (List (List Nat))) : Bool :=
  table.all (okay n) &&
  All (List.range' 1 n) (fun ps => table.any fun cs => decide ((cs.map (profile n)).Perm ps))
    ((subs (List.range' 1 n)).filter fun t => t.contains (n/2) && t.contains ((n+1)/2))
    (choose n (n/2)) (choose n) []

theorem complete_sound {n : Nat} {table : List (List (List Nat))} (h : complete n table = true)
    (low : 1 ≤ n/2) (same : choose n ((n+1)/2) = choose n (n/2)) {ps : List (List Nat)} (c : Counts n ps) :
    ∃ cs, Partition n cs ∧ (cs.map (profile n)).Perm ps := by
  have h := and_split h
  have full : ∀ r, 1 ≤ r → r ≤ n → choose n r = choose n (n/2) → ∀ p ∈ ps, p.contains r = true :=
    fun r a b e => (List.countP_eq_length (fun p : List Nat => p.contains r)).1
      ((c.each r a b).trans (e.trans c.width.symm))
  obtain ⟨q, hq, pq⟩ := all_sound _ _ _ _ _ [] ps h.2
    (fun p hp => List.mem_filter.2 ⟨mem_subs n 1 p (c.ranks p hp).1 (fun r hr => by
        have := (c.ranks p hp).2 r hr; omega), by
        show (p.contains (n/2) && p.contains ((n+1)/2)) = true
        rw [full _ low (by omega) rfl p hp, full _ (by omega) (by omega) same p hp]; rfl⟩)
    c.width
    (fun r hr => by
      have := List.mem_range'_1.1 hr
      exact c.each r (by omega) (by omega))
  obtain ⟨cs, hcs, e⟩ := List.any_eq_true.1 hq
  exact ⟨cs, okay_sound (List.all_eq_true.1 h.1 cs hcs), (of_decide_eq_true e).trans (by simpa using pq)⟩

/-- Chain partitions for 2 labels. -/
def table2 : List (List (List Nat)) := [
  [[1, 3], [2]]]

/-- Chain partitions for 3 labels. -/
def table3 : List (List (List Nat)) := [
  [[1, 3, 7], [2, 6], [4, 5]]]

/-- Chain partitions for 4 labels. -/
def table4 : List (List (List Nat)) := [
  [[1, 3], [5, 7], [9, 15], [2, 6, 14], [8, 10, 11], [4, 12, 13]],
  [[1, 3, 15], [4, 5], [9, 11], [6, 7], [2, 10, 14], [8, 12, 13]],
  [[1, 3], [4, 5], [9, 11, 15], [6, 7], [2, 10, 14], [8, 12, 13]],
  [[1, 3], [4, 5], [9, 11], [6, 7], [2, 10, 14, 15], [8, 12, 13]],
  [[3, 15], [5], [1, 9, 11], [2, 6, 7], [8, 10, 14], [4, 12, 13]],
  [[3], [5, 7], [1, 9, 13], [2, 6, 14], [8, 10, 11], [4, 12, 15]],
  [[3], [1, 5], [8, 9, 11], [4, 6, 7], [2, 10, 14], [12, 13, 15]],
  [[3], [1, 5], [9, 11], [2, 6, 7, 15], [8, 10, 14], [4, 12, 13]],
  [[3], [5], [1, 9, 11, 15], [2, 6, 7], [8, 10, 14], [4, 12, 13]]]

/-- Chain partitions for 5 labels. -/
def table5 : List (List (List Nat)) := [
  [[2, 3, 7], [4, 5, 13], [1, 9, 11], [16, 17, 19], [6, 14, 15], [10, 26, 27], [18, 22, 23], [12, 28, 30], [20, 21, 31], [8, 24, 25, 29]],
  [[1, 3, 7, 31], [4, 5, 13], [8, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [12, 28, 30], [20, 21, 23], [24, 25, 29]],
  [[1, 3, 7], [4, 5, 13], [8, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15, 31], [18, 26, 27], [12, 28, 30], [20, 21, 23], [24, 25, 29]],
  [[3, 7, 31], [5, 13], [1, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [12, 28, 30], [4, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [4, 5, 13, 31], [1, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [12, 28, 30], [20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [4, 5, 13], [1, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15, 31], [18, 26, 27], [12, 28, 30], [20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [4, 5, 13], [1, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [12, 28, 30], [20, 21, 23], [8, 24, 25, 29, 31]],
  [[3, 7, 31], [5, 13], [9, 11], [1, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [4, 12, 28, 30], [16, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [1, 9, 11, 31], [16, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [12, 28, 30], [4, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [1, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15, 31], [18, 26, 27], [12, 28, 30], [4, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [1, 9, 11], [16, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [12, 28, 30], [4, 20, 21, 23, 31], [8, 24, 25, 29]],
  [[3, 7, 31], [5, 13], [9, 11], [1, 17, 19], [6, 22], [10, 14, 15], [2, 18, 26, 27], [4, 12, 28, 30], [16, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 19, 31], [2, 6, 22], [10, 14, 15], [18, 26, 27], [4, 12, 28, 30], [16, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 19], [2, 6, 22], [10, 14, 15, 31], [18, 26, 27], [4, 12, 28, 30], [16, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 19], [2, 6, 22], [10, 14, 15], [18, 26, 27], [4, 12, 28, 30, 31], [16, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7, 31], [5, 13], [9, 11], [1, 17, 21, 23], [6, 22], [10, 26], [2, 18, 19, 27], [4, 12, 14, 15], [16, 20, 28, 30], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 19, 23], [6, 22], [10, 14, 15], [2, 18, 26, 27], [4, 12, 28, 30], [16, 20, 21, 29], [8, 24, 25, 31]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 19], [6, 22], [2, 10, 14, 15], [16, 18, 26, 27], [8, 12, 28, 30], [4, 20, 21, 23], [24, 25, 29, 31]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 19], [6, 22], [10, 14, 15], [2, 18, 26, 27, 31], [4, 12, 28, 30], [16, 20, 21, 23], [8, 24, 25, 29]],
  [[3, 7], [5, 13], [9, 11], [1, 17, 21, 23, 31], [6, 22], [10, 26], [2, 18, 19, 27], [4, 12, 14, 15], [16, 20, 28, 30], [8, 24, 25, 29]]]

theorem complete2 : complete 2 table2 = true := by evaluate

theorem complete3 : complete 3 table3 = true := by evaluate

theorem complete4 : complete 4 table4 = true := by evaluate

theorem complete5 : complete 5 table5 = true := by evaluate

theorem lifts_small {n : Nat} (low : 1 ≤ n) (high : n ≤ 5) {ps : List (List Nat)} (c : Counts n ps) :
    ∃ cs, Partition n cs ∧ (cs.map (profile n)).Perm ps := by
  match n, low, high with
  | 1, _, _ =>
    have e := c.width
    have f := c.each 1 (by decide) (by decide)
    match ps, e with
    | [p], _ =>
      have hp := c.ranks p (List.mem_singleton.2 rfl)
      have : p = [1] := by
        have g : [1].contains 1 = true := rfl
        have in1 : p.contains 1 = true := by
          cases w : p.contains 1 with
          | true => rfl
          | false => rw [List.countP_cons, w] at f; exact absurd f (by decide)
        match p, hp, in1 with
        | [a], hp, _ => have := hp.2 a (List.mem_singleton.2 rfl); rw [show a = 1 by omega]
        | a :: b :: t, hp, _ =>
          have x := hp.2 a (by simp); have y := hp.2 b (by simp)
          have := (List.pairwise_cons.1 hp.1).1 b (by simp); omega
      subst this
      exact ⟨[[1]], okay_sound (by decide), .refl _⟩
  | 2, _, _ => exact complete_sound complete2 (by decide) (by decide) c
  | 3, _, _ => exact complete_sound complete3 (by decide) (by decide) c
  | 4, _, _ => exact complete_sound complete4 (by decide) (by decide) c
  | 5, _, _ => exact complete_sound complete5 (by decide) (by decide) c

/-! ## Every partition satisfies the counting conditions -/

theorem card_succ (n x : Nat) : card (n+1) x = card n x + if x.testBit n then 1 else 0 := by
  unfold card
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : x.testBit n <;> simp [List.filter_cons, h]

theorem card_congr {n x y : Nat} (h : ∀ i < n, x.testBit i = y.testBit i) : card n x = card n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [card_succ, card_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem card_le {n x y : Nat} (h : ∀ i < n, x.testBit i = true → y.testBit i = true) :
    card n x ≤ card n y := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have := h n (by omega)
    rw [card_succ, card_succ]
    cases u : x.testBit n <;> cases v : y.testBit n <;> simp_all <;> omega

theorem card_lt {n x y : Nat} (h : ∀ i < n, x.testBit i = true → y.testBit i = true)
    (d : ∃ i < n, x.testBit i ≠ y.testBit i) : card n x < card n y := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := d; omega
  | succ n ih =>
    have le := card_le fun i (hi : i < n) => h i (by omega)
    have := h n (by omega)
    rw [card_succ, card_succ]
    by_cases e : x.testBit n = y.testBit n
    · have := ih (fun i hi => h i (by omega)) (by
        obtain ⟨i, hi, ne⟩ := d
        refine ⟨i, ?_, ne⟩
        have : i ≠ n := fun w => ne (w ▸ e)
        omega)
      rw [e]; omega
    · cases u : x.testBit n <;> cases v : y.testBit n <;> simp_all <;> omega

/-- A proper subset has fewer labels. -/
theorem card_inside {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n) (h : Inside x y) : card n x < card n y := by
  have sub : ∀ i, x.testBit i = true → y.testBit i = true := by
    intro i hi
    have := congrArg (fun z => z.testBit i) h.1
    simp only [Nat.testBit_and, hi, Bool.true_and] at this
    exact this
  refine card_lt (fun i _ => sub i) ?_
  by_cases w : ∃ i < n, x.testBit i ≠ y.testBit i
  · exact w
  · refine (h.2 (Nat.eq_of_testBit_eq fun i => ?_)).elim
    by_cases hi : i < n
    · by_cases e : x.testBit i = y.testBit i
      · exact e
      · exact (w ⟨i, hi, e⟩).elim
    · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le), Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

/-- There are choose n r sets of size r. -/
theorem count_card : ∀ n r : Nat, (List.range (2^n)).countP (fun x => card n x == r) = choose n r
  | 0, 0 => rfl
  | 0, r+1 => rfl
  | n+1, r => by
    have e : 2^(n+1) = 2^n + 2^n := by rw [Nat.pow_succ]; omega
    have low : ∀ x ∈ List.range (2^n), card (n+1) x = card n x := by
      intro x hx
      rw [card_succ, Nat.testBit_lt_two_pow (List.mem_range.1 hx)]; rfl
    have high : ∀ x ∈ List.range (2^n), card (n+1) (2^n + x) = card n x + 1 := by
      intro x hx
      rw [card_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (List.mem_range.1 hx),
        card_congr (y := x) fun i hi => Nat.testBit_two_pow_add_gt hi x]; rfl
    rw [e, List.range_add, List.countP_append, List.countP_map]
    have a : (List.range (2^n)).countP (fun x => card (n+1) x == r) = choose n r :=
      (List.countP_congr fun x hx => by rw [low x hx]).trans (count_card n r)
    rw [a]
    cases r with
    | zero =>
      have b : (List.range (2^n)).countP ((fun x => card (n+1) x == 0) ∘ (2^n + ·)) = 0 := by
        refine (List.countP_eq_zero _).2 fun x hx => ?_
        show ¬ (card (n+1) (2^n + x) == 0) = true
        rw [high x hx]; simp
      rw [b]; cases n <;> rfl
    | succ r =>
      have b : (List.range (2^n)).countP ((fun x => card (n+1) x == r+1) ∘ (2^n + ·)) = choose n r :=
        (List.countP_congr fun x hx => by
          show (card (n+1) (2^n + x) == r+1) = true ↔ _
          rw [high x hx]; simp).trans (count_card n r)
      rw [b]; exact Nat.add_comm _ _

theorem count_sorted (r : Nat) : ∀ p : List Nat, p.Pairwise (· < ·) →
    p.countP (· == r) = if p.contains r then 1 else 0
  | [], _ => rfl
  | a :: p, h => by
    have h := List.pairwise_cons.1 h
    rw [List.countP_cons, count_sorted r p h.2, List.contains_cons]
    by_cases e : a = r
    · subst e
      have : p.contains a = false := by
        cases w : p.contains a with
        | false => rfl
        | true => exact (Nat.lt_irrefl _ (h.1 a (by simpa using w))).elim
      rw [this]; simp
    · have e1 : (a == r) = false := by simpa using e
      have e2 : (r == a) = false := by simpa using Ne.symm e
      simp [e1, e2]

theorem count_join (n r : Nat) : ∀ cs : List (List Nat), (∀ c ∈ cs, (profile n c).Pairwise (· < ·)) →
    (cs.map (profile n)).countP (fun p => p.contains r) = cs.join.countP (fun x => card n x == r)
  | [], _ => rfl
  | c :: cs, h => by
    have a := count_sorted r _ (h c (List.mem_cons_self _ _))
    have b := count_join n r cs fun d hd => h d (List.mem_cons_of_mem _ hd)
    have e : (profile n c).countP (· == r) = c.countP (fun x => card n x == r) := by
      unfold profile; rw [List.countP_map]; rfl
    rw [List.map_cons, List.countP_cons, b, List.join_cons, List.countP_append, ← e, a]
    exact Nat.add_comm _ _

/-- For every n, the profiles of a partition at minimum width satisfy the counting conditions. -/
theorem counts_of_partition {n : Nat} {cs : List (List Nat)} (h : Partition n cs)
    (w : cs.length = choose n (n/2)) : Counts n (cs.map (profile n)) := by
  have pos : 0 < 2^n := Nat.pos_pow_of_pos n (by decide)
  have mem : ∀ c ∈ cs, ∀ x ∈ c, 1 ≤ x ∧ x < 2^n := by
    intro c hc x hx
    have := List.mem_range'_1.1 (h.once.mem_iff.1 (List.mem_join.2 ⟨c, hc, hx⟩))
    omega
  have sorted : ∀ c ∈ cs, (profile n c).Pairwise (· < ·) := by
    intro c hc
    exact List.pairwise_map.2 ((h.nested c hc).imp_of_mem fun a b i =>
      card_inside (mem c hc _ a).2 (mem c hc _ b).2 i)
  have cnt : ∀ r, 1 ≤ r → (cs.map (profile n)).countP (fun p => p.contains r) = choose n r := by
    intro r hr
    rw [count_join n r cs sorted, h.once.countP_eq, ← count_card n r, List.range_eq_range']
    have e : List.range' 0 (2^n) = 0 :: List.range' 1 (2^n-1) := by
      have : 2^n = (2^n-1)+1 := by omega
      rw [this, List.range'_succ]; rfl
    have z : card n 0 = 0 := by
      have : ∀ m, card m 0 = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [card_succ, ih]; simp
      exact this n
    rw [e, List.countP_cons, z]
    have : (0 == r) = false := by simpa using (by omega : ¬ 0 = r)
    simp [this]
  refine ⟨?_, by rw [List.length_map, w], fun r a _ => cnt r a⟩
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  refine ⟨sorted c hc, fun r hr => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  have m := mem c hc x hx
  constructor
  · have z : card n 0 < card n x := card_inside pos m.2 ⟨Nat.zero_and x, by omega⟩
    omega
  · unfold card
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range]; exact Nat.le_refl _)


/-- For one to five labels, a list of profiles comes from a partition of the nonempty sets into
the fewest chains exactly when it satisfies the counting conditions. -/
theorem lift_iff {n : Nat} (low : 1 ≤ n) (high : n ≤ 5) (ps : List (List Nat)) :
    (∃ cs, Partition n cs ∧ cs.length = choose n (n/2) ∧ (cs.map (profile n)).Perm ps) ↔ Counts n ps := by
  constructor
  · rintro ⟨cs, h, w, e⟩
    have c := counts_of_partition h w
    exact ⟨fun p hp => c.ranks p (e.mem_iff.2 hp), e.length_eq ▸ c.width, fun r a b => e.countP_eq _ ▸ c.each r a b⟩
  · intro c
    obtain ⟨cs, h, e⟩ := lifts_small low high c
    exact ⟨cs, h, by have := e.length_eq; rw [List.length_map] at this; rw [this]; exact c.width, e⟩

/-! ## A regular order in which a list of profiles does not lift -/

/-- Levels of the elements 0, ..., 9. The elements 0 to 4 form one copy and 5 to 9 the other. -/
def level (x : Nat) : Nat := [1, 2, 3, 3, 4].getD (x % 5) 0

/-- Inside one copy every element lies below all elements of higher levels. -/
def Below (x y : Nat) : Prop := x / 5 = y / 5 ∧ level x < level y

instance (x y : Nat) : Decidable (Below x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- Elements of one level have equally many neighbors above and below at every level. -/
theorem regular : ∀ x < 10, ∀ y < 10, level x = level y → ∀ r < 5,
    (List.range 10).countP (fun z => decide (Below x z ∧ level z = r)) =
      (List.range 10).countP (fun z => decide (Below y z ∧ level z = r)) ∧
    (List.range 10).countP (fun z => decide (Below z x ∧ level z = r)) =
      (List.range 10).countP (fun z => decide (Below z y ∧ level z = r)) := by decide

/-- The list that does not lift. -/
def wanted : List (List Nat) := [[1, 2, 3, 4], [3, 4], [1, 3], [2, 3]]

/-- It has one profile for every element of the largest level and the right number of entries at
every level. -/
theorem wanted_counts : wanted.length = (List.range 10).countP (fun x => level x == 3) ∧
    ∀ r < 5, wanted.countP (fun p => p.contains r) = (List.range 10).countP (fun x => level x == r) := by
  decide

/-- All chains with a given profile. -/
def chains : List Nat → List (List Nat)
  | [] => [[]]
  | r :: p => ((List.range 10).filter (fun x => level x == r)).bind fun x =>
      ((chains p).filter fun c => c.all fun y => decide (Below x y)).map (x :: ·)

theorem mem_chains : ∀ c : List Nat, c.Pairwise Below → (∀ x ∈ c, x < 10) → c ∈ chains (c.map level)
  | [], _, _ => List.mem_singleton.2 rfl
  | x :: c, h, m => by
    have h := List.pairwise_cons.1 h
    refine List.mem_bind.2 ⟨x, List.mem_filter.2 ⟨List.mem_range.2 (m x (List.mem_cons_self _ _)), by simp⟩,
      List.mem_map.2 ⟨c, List.mem_filter.2 ⟨mem_chains c h.2 fun y hy => m y (List.mem_cons_of_mem _ hy), ?_⟩, rfl⟩⟩
    exact List.all_eq_true.2 fun y hy => decide_eq_true (h.1 y hy)

theorem perm_of_map {α β : Type} (f : α → β) {xs ys : List β} (h : xs.Perm ys) :
    ∀ l : List α, l.map f = xs → ∃ m : List α, m.Perm l ∧ m.map f = ys := by
  induction h with
  | nil => exact fun l e => ⟨l, .refl _, e⟩
  | cons x _ ih =>
    intro l e
    match l, e with
    | a :: l, e =>
      have e := List.cons.inj e
      obtain ⟨m, p, q⟩ := ih l e.2
      exact ⟨a :: m, .cons a p, by rw [List.map_cons, q, e.1]⟩
  | swap x y t =>
    intro l e
    match l, e with
    | a :: b :: l, e =>
      have e1 := List.cons.inj e; have e2 := List.cons.inj e1.2
      exact ⟨b :: a :: l, .swap a b l, by rw [List.map_cons, List.map_cons, e1.1, e2.1, e2.2]⟩
  | trans _ _ h1 h2 =>
    intro l e
    obtain ⟨m, p, q⟩ := h1 l e
    obtain ⟨k, p', q'⟩ := h2 m q
    exact ⟨k, p'.trans p, q'⟩

theorem none_fits : ((chains [1, 2, 3, 4]).all fun a => (chains [3, 4]).all fun b => (chains [1, 3]).all fun c =>
    (chains [2, 3]).all fun d => !decide ([a, b, c, d].join.Perm (List.range 10))) = true := by evaluate

/-- No partition of this order into chains has the wanted profiles. -/
theorem no_lift : ¬ ∃ cs : List (List Nat), (∀ c ∈ cs, c.Pairwise Below) ∧
    cs.join.Perm (List.range 10) ∧ (cs.map (·.map level)).Perm wanted := by
  rintro ⟨cs, h, once, e⟩
  obtain ⟨ds, p, q⟩ := perm_of_map _ e cs rfl
  have fits : ∀ c ∈ ds, c ∈ chains (c.map level) := fun c hc =>
    mem_chains c (h c (p.mem_iff.1 hc)) fun x hx =>
      List.mem_range.1 (once.mem_iff.1 (List.mem_join.2 ⟨c, p.mem_iff.1 hc, hx⟩))
  have once := p.join.trans once
  have len : ds.length = 4 := by simpa [wanted] using congrArg List.length q
  match ds, len with
  | [a, b, c, d], _ =>
    have e := List.cons.inj q; have f := List.cons.inj e.2; have g := List.cons.inj f.2
    have i := List.cons.inj g.2
    have ha : a ∈ chains [1, 2, 3, 4] := by have := fits a (by simp); rwa [show a.map level = _ from e.1] at this
    have hb : b ∈ chains [3, 4] := by have := fits b (by simp); rwa [show b.map level = _ from f.1] at this
    have hc : c ∈ chains [1, 3] := by have := fits c (by simp); rwa [show c.map level = _ from g.1] at this
    have hd : d ∈ chains [2, 3] := by have := fits d (by simp); rwa [show d.map level = _ from i.1] at this
    have t := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 none_fits a ha) b hb) c hc) d hd
    rw [decide_eq_true once] at t
    exact absurd t (by decide)

end RankLift

#print axioms RankLift.lift_iff
#print axioms RankLift.counts_of_partition
#print axioms RankLift.regular
#print axioms RankLift.wanted_counts
#print axioms RankLift.no_lift
