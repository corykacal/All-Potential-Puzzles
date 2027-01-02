-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import LongPlays
/-!
Long shortest plays with few contacts, one more bar at a time, and dead ends.

* `four_contacts`: for every n from 2 on a machine with 2n-2 bars, at most three places per bar and
  at most four contacts per bar has a shortest play of exactly 3*2^n-2n-2 moves. Theorem 7.
* `witnessed_path`: the legal poses of this machine form a single track of 3*2^n-5 poses. So a
  player can only go on or turn back.
* `one_more_bar`: if two poses of any machine are D moves apart, one more bar with k places gives a
  machine with two poses that are exactly ceil(k/2)(D+2)-2 moves apart. Theorem 3.
* `longest_exists`, `longest_step`, `longest_steps`, `longest_lower`: the largest distance D_k(n)
  exists and is below k^n, D_k(n+1)+2 >= ceil(k/2)(D_k(n)+2), the same for m more bars, and
  D_k(n) >= 2*ceil(k/2)^n-2.
* `combing`: a machine whose poses form a tree, with a dead end of two steps at every second pose of
  a shortest play of exponential length. Theorem 8 (a).
* `branching`: a machine whose poses form a tree, the track of the rings with a further copy of the
  whole track behind every chosen pose. Theorem 8 (b).

What the words mean. A machine has bars on straight tracks, and its rule forbids pairs of places of
two bars. `Machine`, `Legal` and `Slide` are those of PairGates.lean, `Moves`, `Distance` and `rings`
those of LongPlays.lean. A move shifts one bar by one place. `Touch M i j` says that some place of
bar `i` and some place of bar `j` exclude each other. `Longest k n d` says that d is the largest
distance between two connected poses over all machines with n bars of k places. `half k` is k/2
rounded up. `Tree M` says that all legal poses are connected and that a play which never takes back
its last move does not return to its start. Bars are counted from 0 here.

Not covered: bounds from above on the longest play other than k^n, the smallest number of contacts
or places that allows long plays, and any layout of the bars in space.

Needs PairGates.lean and LongPlays.lean. See research/bars/long_plays.md.
-/

namespace FourContacts

open PairGates LongPlays

/-! ## A track that is built bar by bar

A ring may be half only at the last pose of the track so far. So the track is run through, then back.
A witness may be up only at the two ends of the track so far. So the track grows by one pose at
each end. -/

section

/-- The number of the last pose after `n` bars were added. `k i` says that bar `i` is a witness. -/
def span (k : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if k n then span k n + 2 else 2 * span k n + 2

/-- The number of a pose on the track. -/
def num (k : Nat → Bool) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f =>
    if k n then (if f n = 0 then num k n f + 1 else if num k n f = 0 then 0 else span k n + 2)
    else if f n = 0 then num k n f else if f n = 1 then span k n + 1 else 2 * span k n + 2 - num k n f

/-- The poses of the first `n` bars, built up bar by bar. A witness may be up only at the two ends
of the track so far, a ring may be half only at the last pose of it. -/
def Good (k : Nat → Bool) : Nat → (Nat → Nat) → Prop
  | 0, _ => True
  | n+1, f => Good k n f ∧
    if k n then f n = 0 ∨ (f n = 1 ∧ (num k n f = 0 ∨ num k n f = span k n))
    else f n = 0 ∨ f n = 2 ∨ (f n = 1 ∧ num k n f = span k n)

variable {k : Nat → Bool} {n : Nat} {f g : Nat → Nat}

theorem num_le (f : Nat → Nat) : ∀ n, num k n f ≤ span k n
  | 0 => Nat.le_refl 0
  | n+1 => by
    have := num_le f n
    rw [num, span]
    split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

theorem num_same : ∀ n, (∀ j, j < n → f j = g j) → num k n f = num k n g
  | 0, _ => rfl
  | n+1, e => by
    unfold num
    rw [num_same n fun j hj => e j (by omega), e n (by omega)]

theorem good_same : ∀ n, (∀ j, j < n → f j = g j) → Good k n f → Good k n g
  | 0, _, _ => trivial
  | n+1, e, h => by
    have s : num k n f = num k n g := num_same n fun j hj => e j (by omega)
    refine ⟨good_same n (fun j hj => e j (by omega)) h.1,?_⟩
    have := h.2
    rwa [s, e n (by omega)] at this

theorem span_pos : ∀ n, 0 < n → 2 ≤ span k n
  | 0, h => absurd h (by omega)
  | n+1, _ => by rw [span]; split <;> omega

/-- The five ways in which the last bar can stand, with the number of the pose. -/
theorem cases_last (h : Good k (n+1) f) :
    (k n = true ∧ span k (n+1) = span k n + 2 ∧
      ((f n = 0 ∧ num k (n+1) f = num k n f + 1) ∨
       (f n = 1 ∧ num k n f = 0 ∧ num k (n+1) f = 0) ∨
       (f n = 1 ∧ num k n f = span k n ∧ num k n f ≠ 0 ∧ num k (n+1) f = span k n + 2))) ∨
    (k n = false ∧ span k (n+1) = 2 * span k n + 2 ∧
      ((f n = 0 ∧ num k (n+1) f = num k n f) ∨
       (f n = 1 ∧ num k n f = span k n ∧ num k (n+1) f = span k n + 1) ∨
       (f n = 2 ∧ num k (n+1) f = 2 * span k n + 2 - num k n f))) := by
  have b := h.2
  cases e : k n with
  | true =>
    left
    rw [e, if_pos rfl] at b
    refine ⟨rfl,by simp [span, e],?_⟩
    by_cases z : num k n f = 0
    · rcases b with x | ⟨x,_⟩
      · exact .inl ⟨x,by simp [num, e, x]⟩
      · exact .inr (.inl ⟨x,z,by simp [num, e, x, z]⟩)
    · rcases b with x | ⟨x,y⟩
      · exact .inl ⟨x,by simp [num, e, x]⟩
      · exact .inr (.inr ⟨x,y.resolve_left z,z,by simp [num, e, x, z]⟩)
  | false =>
    right
    rw [e, if_neg (by decide)] at b
    refine ⟨rfl,by simp [span, e],?_⟩
    rcases b with x | x | ⟨x,y⟩
    · exact .inl ⟨x,by simp [num, e, x]⟩
    · exact .inr (.inr ⟨x,by simp [num, e, x]⟩)
    · exact .inr (.inl ⟨x,y,by simp [num, e, x]⟩)

theorem num_inj : ∀ n, Good k n f → Good k n g → num k n f = num k n g → ∀ j, j < n → f j = g j
  | 0, _, _, _, j, hj => absurd hj (by omega)
  | n+1, a, b, e, j, hj => by
    have lf := num_le (k := k) f n; have lg := num_le (k := k) g n
    have key : f n = g n ∧ num k n f = num k n g := by
      rcases cases_last a with ⟨x,_,h | h | h⟩ | ⟨x,_,h | h | h⟩ <;>
      rcases cases_last b with ⟨y,_,i | i | i⟩ | ⟨y,_,i | i | i⟩ <;>
      first
      | exact absurd (x.symm.trans y) (by decide)
      | omega
    by_cases c : j = n
    · rw [c]; exact key.1
    · exact num_inj n a.1 b.1 key.2 j (by omega)

theorem near_num : ∀ n, Good k n f → Good k n g → Near n f g →
    num k n g = num k n f + 1 ∨ num k n f = num k n g + 1
  | 0, _, _, h => by obtain ⟨i,hi,_⟩ := h; exact absurd hi (by omega)
  | n+1, a, b, h => by
    obtain ⟨i,hi,one,rest⟩ := h
    have lf := num_le (k := k) f n; have lg := num_le (k := k) g n
    by_cases c : i = n
    · subst c
      have e : num k i g = num k i f := num_same i fun j hj => rest j (by omega) (by omega)
      rcases cases_last a with ⟨x,_,h | h | h⟩ | ⟨x,_,h | h | h⟩ <;>
      rcases cases_last b with ⟨y,_,i | i | i⟩ | ⟨y,_,i | i | i⟩ <;>
      first
      | exact absurd (x.symm.trans y) (by decide)
      | omega
    · have eq : g n = f n := rest n (by omega) (by omega)
      have ih := near_num n a.1 b.1 ⟨i,by omega,one,fun j hj ne => rest j (by omega) ne⟩
      have far : num k n f = num k n g → f i = g i := fun e => num_inj n a.1 b.1 e i (by omega)
      have big := span_pos (k := k) n (by omega)
      rcases cases_last a with ⟨x,_,h | h | h⟩ | ⟨x,_,h | h | h⟩ <;>
      rcases cases_last b with ⟨y,_,i | i | i⟩ | ⟨y,_,i | i | i⟩ <;>
      first
      | exact absurd (x.symm.trans y) (by decide)
      | omega

theorem num_near : ∀ n, Good k n f → Good k n g →
    (num k n g = num k n f + 1 ∨ num k n f = num k n g + 1) → Near n f g
  | 0, _, _, h => by
    have : num k 0 f = 0 := rfl
    have : num k 0 g = 0 := rfl
    omega
  | n+1, a, b, h => by
    have lf := num_le (k := k) f n; have lg := num_le (k := k) g n
    have key : (f n = g n ∧ (num k n g = num k n f + 1 ∨ num k n f = num k n g + 1)) ∨
        ((g n = f n + 1 ∨ f n = g n + 1) ∧ num k n f = num k n g) := by
      rcases cases_last a with ⟨x,_,h | h | h⟩ | ⟨x,_,h | h | h⟩ <;>
      rcases cases_last b with ⟨y,_,i | i | i⟩ | ⟨y,_,i | i | i⟩ <;>
      first
      | exact absurd (x.symm.trans y) (by decide)
      | omega
    rcases key with ⟨e,h⟩ | ⟨one,e⟩
    · obtain ⟨i,hi,one,rest⟩ := num_near n a.1 b.1 h
      refine ⟨i,by omega,one,fun j hj ne => ?_⟩
      by_cases c : j = n
      · rw [c]; exact e.symm
      · exact rest j (by omega) ne
    · have s := num_inj n a.1 b.1 e
      exact ⟨n,by omega,one,fun j hj ne => (s j (by omega)).symm⟩

theorem num_onto (k0 : k 0 = false) : ∀ n r, r ≤ span k n → ∃ f, Good k n f ∧ num k n f = r
  | 0, r, h => ⟨fun _ => 0,trivial,by have : span k 0 = 0 := rfl; exact (by omega : 0 = r)⟩
  | n+1, r, h => by
    have at_n : ∀ (f : Nat → Nat) a, set f n a n = a := fun f a => if_pos rfl
    have off : ∀ (f : Nat → Nat) a, num k n (set f n a) = num k n f := fun f a =>
      num_same n fun j hj => if_neg (by omega)
    have keep : ∀ (f : Nat → Nat) a, Good k n f → Good k n (set f n a) := fun f a =>
      good_same n fun j hj => (if_neg (by omega)).symm
    have put : ∀ s a, s ≤ span k n →
        (if k n then a = 0 ∨ (a = 1 ∧ (s = 0 ∨ s = span k n)) else
          a = 0 ∨ a = 2 ∨ (a = 1 ∧ s = span k n)) →
        (if k n then (if a = 0 then s + 1 else if s = 0 then 0 else span k n + 2)
          else if a = 0 then s else if a = 1 then span k n + 1 else 2 * span k n + 2 - s) = r →
        ∃ f, Good k (n+1) f ∧ num k (n+1) f = r := by
      intro s a hs ok hit
      obtain ⟨f,gf,e⟩ := num_onto k0 n s hs
      refine ⟨set f n a,⟨keep f a gf,?_⟩,?_⟩
      · rw [at_n, off, e]; exact ok
      · unfold num; rw [at_n, off, e]; exact hit
    rw [span] at h
    cases e : k n with
    | true =>
      simp only [e, if_true] at h put
      by_cases a0 : r = 0
      · exact put 0 1 (by omega) (by omega) (by simp [a0])
      · by_cases a1 : r ≤ span k n + 1
        · exact put (r-1) 0 (by omega) (by omega) (by simp; omega)
        · have z : span k n ≠ 0 := by
            cases n with
            | zero => rw [k0] at e; cases e
            | succ n => have := span_pos (k := k) (n+1) (by omega); omega
          exact put (span k n) 1 (by omega) (by omega) (by simp [z]; omega)
    | false =>
      simp only [e, if_false, Bool.false_eq_true] at h put
      by_cases a0 : r ≤ span k n
      · exact put r 0 (by omega) (by omega) (by simp)
      · by_cases a1 : r = span k n + 1
        · exact put (span k n) 1 (by omega) (by omega) (by simp; omega)
        · exact put (2 * span k n + 2 - r) 2 (by omega) (by omega) (by simp; omega)

end

/-! ## The rule of the machine against the built track -/

section

/-- In the order of building, the bars 2, 4, 6, ... are witnesses. -/
def wit (i : Nat) : Bool := decide (2 ≤ i ∧ i % 2 = 0)

theorem wit_yes {i : Nat} (h : 2 ≤ i ∧ i % 2 = 0) : wit i = true := decide_eq_true h
theorem wit_no {i : Nat} (h : ¬(2 ≤ i ∧ i % 2 = 0)) : wit i = false := decide_eq_false h

/-- The rule of the first `n` bars, in the order ring, ring, witness, ring, witness, ring, ... -/
structure Ok (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ i, i < n → f i ≤ 2
  two : ∀ i, i < n → 2 ≤ i → i % 2 = 0 → f i ≤ 1
  one : 1 < n → f 1 = 1 → f 0 = 2
  first : 2 < n → f 2 = 1 → f 0 = 0
  ring : ∀ i, i % 2 = 1 → i + 2 < n → f (i+2) = 1 → f i = 2 ∧ f (i+1) = 1
  flag : ∀ i, i % 2 = 1 → i + 3 < n → f (i+3) = 1 → f i = 0 ∧ f (i+1) = 1

/-- All witnesses are up, the last ring stands at `v` and the other rings are out. -/
structure End (n v : Nat) (f : Nat → Nat) : Prop where
  up : ∀ i, i < n → 2 ≤ i → i % 2 = 0 → f i = 1
  out : ∀ i, i + 1 < n → (i = 0 ∨ i % 2 = 1 ∧ i + 2 < n) → f i = 0
  last : ∀ i, (i = 0 ∨ i % 2 = 1) → (i + 1 = n ∨ i + 2 = n ∧ 1 ≤ i) → f i = v

variable {n : Nat} {f g : Nat → Nat}

theorem Ok.down (h : Ok (n+1) f) : Ok n f :=
  ⟨fun i hi => h.low i (by omega),fun i hi => h.two i (by omega),fun hi => h.one (by omega),
    fun hi => h.first (by omega),fun i a b => h.ring i a (by omega),fun i a b => h.flag i a (by omega)⟩

theorem end_ring {v : Nat} (r : n = 0 ∨ n % 2 = 1) : End (n+1) v f ↔ End n 0 f ∧ f n = v := by
  constructor
  · intro h
    refine ⟨⟨fun i hi => h.up i (by omega),fun i hi k => h.out i (by omega) (by omega),?_⟩,
      h.last n r (.inl rfl)⟩
    intro i a b
    exact h.out i (by omega) (by omega)
  · intro ⟨h,e⟩
    refine ⟨fun i hi a b => h.up i (by omega) a b,?_,?_⟩
    · intro i hi k
      by_cases c : i + 2 < n
      · exact h.out i (by omega) (by omega)
      · exact h.last i (by omega) (by omega)
    · intro i a b
      have : i = n := by omega
      rw [this]; exact e

theorem end_flag {v : Nat} (r : 2 ≤ n ∧ n % 2 = 0) : End (n+1) v f ↔ End n v f ∧ f n = 1 := by
  constructor
  · intro h
    refine ⟨⟨fun i hi => h.up i (by omega),fun i hi k => h.out i (by omega) (by omega),?_⟩,
      h.up n (by omega) r.1 r.2⟩
    intro i a b
    exact h.last i a (by omega)
  · intro ⟨h,e⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi a b
      by_cases c : i = n
      · rw [c]; exact e
      · exact h.up i (by omega) a b
    · intro i hi k
      exact h.out i (by omega) (by omega)
    · intro i a b
      exact h.last i a (by omega)

/-- The two ends of the track. -/
theorem num_ends : ∀ n, Good wit n f →
    (num wit n f = 0 ↔ End n 0 f) ∧ (num wit n f = span wit n ↔ End n 2 f)
  | 0, _ => by
    have e : ∀ v, End 0 v f := fun v =>
      ⟨fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega),fun i _ b => by omega⟩
    exact ⟨⟨fun _ => e 0,fun _ => rfl⟩,⟨fun _ => e 2,fun _ => rfl⟩⟩
  | n+1, h => by
    have ih := num_ends n h.1
    have le := num_le (k := wit) f n
    have sp := span_pos (k := wit) n
    by_cases r : 2 ≤ n ∧ n % 2 = 0
    · rw [end_flag r, end_flag r, ← ih.1, ← ih.2]
      have := sp (by omega)
      rcases cases_last h with ⟨_,_,c⟩ | ⟨x,_⟩
      · rcases c with c | c | c <;> constructor <;> constructor <;> omega
      · rw [wit_yes r] at x; cases x
    · rw [end_ring (by omega), end_ring (by omega), ← ih.1]
      rcases cases_last h with ⟨x,_⟩ | ⟨_,_,c⟩
      · rw [wit_no r] at x; cases x
      · rcases c with c | c | c <;> constructor <;> constructor <;> omega

/-- A witness that is up fixes all earlier bars except the ring before it. -/
theorem up_all (h : Ok n f) : ∀ m, 2 * m + 2 < n → f (2*m+2) = 1 →
    (∀ i, i < 2*m+1 → (2 ≤ i ∧ i % 2 = 0 → f i = 1) ∧ (i = 0 ∨ i % 2 = 1 → f i = 0)) ∧
      (f (2*m+1) = 0 ∨ f (2*m+1) = 2)
  | 0, hi, e => by
    have z := h.first hi e
    refine ⟨fun i hi => ?_,?_⟩
    · have : i = 0 := by omega
      subst this
      exact ⟨fun k => by omega,fun _ => z⟩
    · have := h.one (by omega)
      have := h.low 1 (by omega)
      show f 1 = 0 ∨ f 1 = 2
      omega
  | m+1, hi, e => by
    have a := h.flag (2*m+1) (by omega) (by omega) e
    have ih := (up_all h m (by omega) a.2).1
    refine ⟨fun i hi => ?_,?_⟩
    · by_cases c : i < 2*m+1
      · exact ih i c
      · by_cases d : i = 2*m+1
        · rw [d]; exact ⟨fun k => by omega,fun _ => a.1⟩
        · have : i = 2*m+1+1 := by omega
          rw [this]; exact ⟨fun _ => a.2,fun k => by omega⟩
    · have b := h.ring (2*m+1) (by omega) (by omega)
      have := h.low (2*m+1+2) (by omega)
      show f (2*m+1+2) = 0 ∨ f (2*m+1+2) = 2
      omega

theorem ok_good : ∀ n, Ok n f ↔ Good wit n f
  | 0 => ⟨fun _ => trivial,fun _ => ⟨fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega),
      fun hi => absurd hi (by omega),fun hi => absurd hi (by omega),fun i _ hi => absurd hi (by omega),
      fun i _ hi => absurd hi (by omega)⟩⟩
  | n+1 => by
    have ih := ok_good n
    constructor
    · intro h
      have gn := ih.1 h.down
      have ends := num_ends n gn
      refine ⟨gn,?_⟩
      by_cases r : 2 ≤ n ∧ n % 2 = 0
      · rw [wit_yes r, if_pos rfl, ends.1, ends.2]
        have := h.two n (by omega) r.1 r.2
        by_cases z : f n = 0
        · exact .inl z
        · refine .inr ⟨by omega,?_⟩
          obtain ⟨m,hm⟩ : ∃ m, n = 2*m+2 := ⟨n/2-1,by omega⟩
          subst hm
          obtain ⟨a,b⟩ := up_all h m (by omega) (by omega)
          have mk : ∀ v, f (2*m+1) = v → End (2*m+2) v f := by
            intro v e
            refine ⟨?_,?_,?_⟩
            · intro i hi k l; exact (a i (by omega)).1 ⟨k,l⟩
            · intro i hi k; exact (a i (by omega)).2 (by omega)
            · intro i k l
              have : i = 2*m+1 := by omega
              rw [this]; exact e
          exact b.imp (mk 0) (mk 2)
      · rw [wit_no r, if_neg (by decide), ends.2]
        have := h.low n (by omega)
        by_cases z : f n = 1
        · refine .inr (.inr ⟨z,?_⟩)
          by_cases n0 : n = 0
          · subst n0
            exact ⟨fun i hi => absurd hi (by omega),fun i hi => absurd hi (by omega),
              fun i _ b => by omega⟩
          by_cases n1 : n = 1
          · subst n1
            have := h.one (by omega) z
            refine ⟨fun i hi => by omega,fun i hi => by omega,fun i _ b => ?_⟩
            have : i = 0 := by omega
            rw [this]; assumption
          obtain ⟨m,hm⟩ : ∃ m, n = 2*m+3 := ⟨n/2-1,by omega⟩
          subst hm
          obtain ⟨c,d⟩ := h.ring (2*m+1) (by omega) (by omega) z
          obtain ⟨a,_⟩ := up_all h m (by omega) d
          refine ⟨?_,?_,?_⟩
          · intro i hi k l
            by_cases e : i = 2*m+2
            · rw [e]; exact d
            · exact (a i (by omega)).1 ⟨k,l⟩
          · intro i hi k; exact (a i (by omega)).2 (by omega)
          · intro i k l
            have : i = 2*m+1 := by omega
            rw [this]; exact c
        · omega
    · intro h
      have o := ih.2 h.1
      have ends := num_ends n h.1
      have l := h.2
      have flagCase : 2 ≤ n ∧ n % 2 = 0 → f n = 0 ∨ f n = 1 ∧ (End n 0 f ∨ End n 2 f) := by
        intro r; rwa [wit_yes r, if_pos rfl, ends.1, ends.2] at l
      have ringCase : ¬(2 ≤ n ∧ n % 2 = 0) → f n = 0 ∨ f n = 2 ∨ f n = 1 ∧ End n 2 f := by
        intro r; rwa [wit_no r, if_neg (by decide), ends.2] at l
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro i hi
        by_cases c : i = n
        · rw [c]
          by_cases r : 2 ≤ n ∧ n % 2 = 0
          · have := flagCase r; omega
          · have := ringCase r; omega
        · exact o.low i (by omega)
      · intro i hi a b
        by_cases c : i = n
        · subst c; have := flagCase ⟨a,b⟩; omega
        · exact o.two i (by omega) a b
      · intro hi e
        by_cases c : n = 1
        · subst c
          have := ringCase (by omega)
          rcases this with k | k | k
          · omega
          · omega
          · exact k.2.last 0 (.inl rfl) (.inl rfl)
        · exact o.one (by omega) e
      · intro hi e
        by_cases c : n = 2
        · subst c
          rcases flagCase (by omega) with k | ⟨_,k | k⟩
          · omega
          · exact k.out 0 (by omega) (.inl rfl)
          · exact k.out 0 (by omega) (.inl rfl)
        · exact o.first (by omega) e
      · intro i a hi e
        by_cases c : n = i + 2
        · subst c
          rcases ringCase (by omega) with k | k | k
          · omega
          · omega
          · exact ⟨k.2.last i (.inr a) (by omega),k.2.up (i+1) (by omega) (by omega) (by omega)⟩
        · exact o.ring i a (by omega) e
      · intro i a hi e
        by_cases c : n = i + 3
        · subst c
          rcases flagCase (by omega) with k | ⟨_,k | k⟩
          · omega
          · exact ⟨k.out i (by omega) (by omega),k.up (i+1) (by omega) (by omega) (by omega)⟩
          · exact ⟨k.out i (by omega) (by omega),k.up (i+1) (by omega) (by omega) (by omega)⟩
        · exact o.flag i a (by omega) e

theorem span_wit : ∀ m, span wit (2*m+2) + 6 = 12 * 2^m
  | 0 => by decide
  | m+1 => by
    have ih := span_wit m
    have a : span wit (2*m+2+1) = span wit (2*m+2) + 2 := by
      rw [span, wit_yes (by omega), if_pos rfl]
    have b : span wit (2*m+2+1+1) = 2 * span wit (2*m+2+1) + 2 := by
      rw [span, wit_no (by omega), if_neg (by decide)]
    have c : 2*(m+1)+2 = 2*m+2+1+1 := by omega
    rw [Nat.pow_succ]
    rw [c]; omega

theorem num_zeros : ∀ m, num wit (2*m+1) (fun _ => 0) = m ∧ num wit (2*m+2) (fun _ => 0) = m
  | 0 => by decide
  | m+1 => by
    have ih := (num_zeros m).2
    have a : num wit (2*m+2+1) (fun _ => 0) = m + 1 := by
      rw [num, wit_yes (by omega), if_pos rfl, if_pos rfl, ih]
    have b : num wit (2*m+2+1+1) (fun _ => 0) = m + 1 := by
      rw [num, wit_no (by omega), if_neg (by decide), if_pos rfl, a]
    exact ⟨a,b⟩

end

/-! ## Theorem 7: three places and at most four contacts -/

section
universe u

/-- A machine whose legal poses are numbered without gaps, each number once, so that a step leads
exactly to a neighboring number. -/
structure Track {I : Type u} (M : Machine I) (mark : (I → Nat) → Nat) (size : Nat) : Prop where
  below : ∀ p, M.Legal p → mark p < size
  once : ∀ p q, M.Legal p → M.Legal q → mark p = mark q → p = q
  onto : ∀ r, r < size → ∃ p, M.Legal p ∧ mark p = r
  step : ∀ p q, M.Legal p → M.Legal q →
    ((∃ i, Slide i p q) ↔ mark q = mark p + 1 ∨ mark p = mark q + 1)

variable {I : Type u} {M : Machine I} {mark : (I → Nat) → Nat} {size : Nat} {p q : I → Nat}

theorem Track.moves (T : Track M mark size) {m : Nat} (h : Moves M p m q) :
    mark q ≤ mark p + m ∧ mark p ≤ mark q + m := by
  induction h with
  | stop => omega
  | slide lp lq s _ ih =>
    have := (T.step _ _ lp lq).1 ⟨_,s⟩
    omega

theorem Track.play (T : Track M mark size) (lq : M.Legal q) : ∀ m p, M.Legal p →
    mark q = mark p + m → Moves M p m q
  | 0, p, lp, e => by
    have : p = q := T.once p q lp lq e.symm
    rw [this]; exact .stop q
  | m+1, p, lp, e => by
    have top := T.below q lq
    obtain ⟨t,lt,h⟩ := T.onto (mark p + 1) (by omega)
    obtain ⟨i,s⟩ := (T.step p t lp lt).2 (.inl h)
    exact .slide lp lt s (T.play lq m t lt (by omega))

/-- On a track the distance of two poses is the difference of their numbers. -/
theorem Track.distance (T : Track M mark size) (lp : M.Legal p) (lq : M.Legal q)
    (h : mark p ≤ mark q) : Distance M p q (mark q - mark p) := by
  refine ⟨T.play lq _ p lp (by omega),?_⟩
  intro k a
  have := T.moves a
  omega

/-- Bars `i` and `j` touch: some two of their places exclude each other. -/
def Touch (M : Machine I) (i j : I) : Prop :=
  i ≠ j ∧ ∃ a b, a ≤ M.top i ∧ b ≤ M.top j ∧ ¬(M.ok i j a b ∧ M.ok j i b a)

end

section

/-- The rings with witnesses. Bars 0 to n-1 are rings with the places 0 (out), 1 (half) and 2 (in).
Bars n to 2n-3 are witnesses with the places 0 (down) and 1 (up). Ring `i` may be half only if ring
`i-1` is in and witness `n+i-2` is up. Witness `n+s` may be up only if ring `s` is out and witness
`n+s-1` is up. Conditions on bars that do not exist are dropped. -/
def witnessed (n : Nat) : Machine (Fin (2*n-2)) where
  top i := if i.val < n then 2 else 1
  ok i j a b := a = 1 →
    (i.val < n → (j.val + 1 = i.val → b = 2) ∧ (n ≤ j.val → j.val + 2 = n + i.val → b = 1)) ∧
    (n ≤ i.val → (n + j.val = i.val → b = 0) ∧ (n ≤ j.val → j.val + 1 = i.val → b = 1))

/-- Only ring `n-1`, the last one, is in. All other rings are out and all witnesses are down. -/
def onlyLast (n : Nat) : Fin (2*n-2) → Nat := fun i => if i.val + 1 = n then 2 else 0

/-- The bar that is added as number `i`: ring, ring, witness, ring, witness, ring, ... -/
def seat (n i : Nat) : Nat := if i = 0 then 0 else if i % 2 = 1 then i/2 + 1 else n + i/2 - 1

/-- The inverse of `seat`. -/
def turn (n b : Nat) : Nat := if b = 0 then 0 else if b < n then 2*b - 1 else 2*(b-n) + 2

variable {n : Nat} {p q : Fin (2*n-2) → Nat}

theorem seat_lt {i : Nat} (h : i < 2*n-2) : seat n i < 2*n-2 := by
  unfold seat; split
  · omega
  · split <;> omega

theorem turn_lt {b : Nat} (h : b < 2*n-2) : turn n b < 2*n-2 := by
  unfold turn; split
  · omega
  · split <;> omega

theorem turn_seat {i : Nat} (h : i < 2*n-2) : turn n (seat n i) = i := by
  unfold seat; split
  · unfold turn; rw [if_pos rfl]; omega
  · split
    · unfold turn; rw [if_neg (by omega), if_pos (by omega)]; omega
    · unfold turn; rw [if_neg (by omega), if_neg (by omega)]; omega

theorem seat_turn {b : Nat} : seat n (turn n b) = b := by
  unfold turn; split
  · unfold seat; rw [if_pos rfl]; omega
  · split
    · unfold seat; rw [if_neg (by omega), if_pos (by omega)]; omega
    · unfold seat; rw [if_neg (by omega), if_neg (by omega)]; omega

/-- The places of the bars in the order of building. -/
def line (p : Fin (2*n-2) → Nat) : Nat → Nat := fun i => ext p (seat n i)

/-- The rule of the machine in plain numbers. -/
structure Rule (n : Nat) (f : Nat → Nat) : Prop where
  ring : ∀ i, i < n → f i ≤ 2
  flag : ∀ s, s + 2 < n → f (n+s) ≤ 1
  ringRing : ∀ i, i + 1 < n → f (i+1) = 1 → f i = 2
  ringFlag : ∀ i, i + 2 < n → f (i+2) = 1 → f (n+i) = 1
  flagRing : ∀ s, s + 2 < n → f (n+s) = 1 → f s = 0
  flagFlag : ∀ s, s + 3 < n → f (n+s+1) = 1 → f (n+s) = 1

theorem legal_rule (h : 2 ≤ n) : (witnessed n).Legal p ↔ Rule n (ext p) := by
  have ne : ∀ {a b : Nat} (ha : a < 2*n-2) (hb : b < 2*n-2), a ≠ b →
      (⟨a,ha⟩ : Fin (2*n-2)) ≠ ⟨b,hb⟩ := fun _ _ k e => k (congrArg Fin.val e)
  constructor
  · intro l
    have low := fun a (ha : a < 2*n-2) => l.low ⟨a,ha⟩
    have fit := fun a b (ha : a < 2*n-2) (hb : b < 2*n-2) (k : a ≠ b) => l.fit ⟨a,ha⟩ ⟨b,hb⟩ (ne ha hb k)
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      have := low i (by omega)
      rw [ext_lt p (by omega)]
      simpa [witnessed, hi] using this
    · intro s hs
      have := low (n+s) (by omega)
      rw [ext_lt p (by omega)]
      have : p ⟨n+s,_⟩ ≤ if n + s < n then 2 else 1 := this
      rwa [if_neg (by omega)] at this
    · intro i hi e
      rw [ext_lt p (by omega)] at e ⊢
      exact ((fit (i+1) i (by omega) (by omega) (by omega) e).1 hi).1 rfl
    · intro i hi e
      rw [ext_lt p (by omega)] at e ⊢
      exact ((fit (i+2) (n+i) (by omega) (by omega) (by omega) e).1 hi).2
        (by show n ≤ n + i; omega) (by show n + i + 2 = n + (i + 2); omega)
    · intro s hs e
      rw [ext_lt p (by omega)] at e ⊢
      exact ((fit (n+s) s (by omega) (by omega) (by omega) e).2 (by show n ≤ n + s; omega)).1 rfl
    · intro s hs e
      rw [ext_lt p (by omega)] at e ⊢
      exact ((fit (n+s+1) (n+s) (by omega) (by omega) (by omega) e).2
        (by show n ≤ n + s + 1; omega)).2 (by show n ≤ n + s; omega) rfl
  · intro r
    constructor
    · intro i
      have hi := i.isLt
      show p i ≤ if i.val < n then 2 else 1
      rw [← ext_fin p i]
      split
      · exact r.ring _ (by assumption)
      · have := r.flag (i.val - n) (by omega)
        rwa [show n + (i.val - n) = i.val by omega] at this
    · intro i j _ e
      have hi := i.isLt
      have e : ext p i.val = 1 := (ext_fin p i).trans e
      show (_ → (_ → p j = 2) ∧ (_ → _ → p j = 1)) ∧ (_ → (_ → p j = 0) ∧ (_ → _ → p j = 1))
      rw [← ext_fin p j]
      refine ⟨fun _ => ⟨fun b => ?_,fun b c => ?_⟩,fun _ => ⟨fun b => ?_,fun b c => ?_⟩⟩
      · exact r.ringRing j.val (by omega) (by rw [b]; exact e)
      · have := r.ringFlag (i.val - 2) (by omega) (by rw [show i.val - 2 + 2 = i.val by omega]; exact e)
        rwa [show n + (i.val - 2) = j.val by omega] at this
      · exact r.flagRing j.val (by omega) (by rw [b]; exact e)
      · have := r.flagFlag (j.val - n) (by omega)
          (by rw [show n + (j.val - n) + 1 = i.val by omega]; exact e)
        rwa [show n + (j.val - n) = j.val by omega] at this

theorem seat_odd {n i j : Nat} (h : i = 2*j+1) : seat n i = j + 1 := by
  unfold seat; rw [if_neg (by omega), if_pos (by omega)]; omega

theorem seat_even {n i j : Nat} (h : i = 2*j+2) : seat n i = n + j := by
  unfold seat; rw [if_neg (by omega), if_neg (by omega)]; omega

theorem rule_ok {f : Nat → Nat} (h : 2 ≤ n) : Rule n f ↔ Ok (2*n-2) (fun i => f (seat n i)) := by
  constructor
  · intro r
    have odd : ∀ j, j + 1 < n → f (seat n (2*j+1)) ≤ 2 := fun j hj => by
      rw [seat_odd rfl]; exact r.ring _ hj
    have even : ∀ j, j + 2 < n → f (seat n (2*j+2)) ≤ 1 := fun j hj => by
      rw [seat_even rfl]; exact r.flag _ hj
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      show f (seat n i) ≤ 2
      by_cases z : i = 0
      · rw [z]; exact r.ring 0 (by omega)
      · by_cases o : i % 2 = 1
        · rw [show i = 2*(i/2)+1 by omega]; exact odd _ (by omega)
        · rw [show i = 2*(i/2-1)+2 by omega]; have := even (i/2-1) (by omega); omega
    · intro i hi a b
      show f (seat n i) ≤ 1
      rw [show i = 2*(i/2-1)+2 by omega]; exact even _ (by omega)
    · exact fun _ e => r.ringRing 0 (by omega) e
    · intro hi e
      have e : f (seat n (2*0+2)) = 1 := e
      rw [seat_even rfl] at e
      exact r.flagRing 0 (by omega) e
    · intro i a hi e
      have e : f (seat n (i+2)) = 1 := e
      show f (seat n i) = 2 ∧ f (seat n (i+1)) = 1
      rw [seat_odd (show i + 2 = 2*(i/2+1)+1 by omega)] at e
      rw [seat_odd (show i = 2*(i/2)+1 by omega), seat_even (show i+1 = 2*(i/2)+2 by omega)]
      exact ⟨r.ringRing _ (by omega) e,r.ringFlag _ (by omega) e⟩
    · intro i a hi e
      have e : f (seat n (i+3)) = 1 := e
      show f (seat n i) = 0 ∧ f (seat n (i+1)) = 1
      rw [seat_even (show i + 3 = 2*(i/2+1)+2 by omega)] at e
      rw [seat_odd (show i = 2*(i/2)+1 by omega), seat_even (show i+1 = 2*(i/2)+2 by omega)]
      exact ⟨r.flagRing _ (by omega) e,r.flagFlag _ (by omega) e⟩
  · intro r
    have odd : ∀ j, seat n (2*j+1) = j + 1 := fun j => seat_odd rfl
    have even : ∀ j, seat n (2*j+2) = n + j := fun j => seat_even rfl
    have ringF : ∀ i, i + 3 ≤ n → f (i+2) = 1 → f (i+1) = 2 ∧ f (n+i) = 1 := by
      intro i hi e
      have := r.ring (2*i+1) (by omega) (by omega)
        (by show f (seat n (2*(i+1)+1)) = 1; rw [odd]; exact e)
      have : f (seat n (2*i+1)) = 2 ∧ f (seat n (2*i+2)) = 1 := this
      rwa [odd, even] at this
    have flagF : ∀ s, s + 3 < n → f (n+s+1) = 1 → f (s+1) = 0 ∧ f (n+s) = 1 := by
      intro s hs e
      have := r.flag (2*s+1) (by omega) (by omega)
        (by show f (seat n (2*(s+1)+2)) = 1; rw [even]; exact e)
      have : f (seat n (2*s+1)) = 0 ∧ f (seat n (2*s+2)) = 1 := this
      rwa [odd, even] at this
    refine ⟨?_,?_,?_,fun i hi e => (ringF i hi e).2,?_,fun s hs e => (flagF s hs e).2⟩
    · intro i hi
      cases i with
      | zero => exact r.low 0 (by omega)
      | succ i =>
        have : f (seat n (2*i+1)) ≤ 2 := r.low (2*i+1) (by omega)
        rwa [odd] at this
    · intro s hs
      have : f (seat n (2*s+2)) ≤ 1 := r.two (2*s+2) (by omega) (by omega) (by omega)
      rwa [even] at this
    · intro i hi e
      cases i with
      | zero => exact r.one (by omega) e
      | succ i => exact (ringF i (by omega) e).1
    · intro s hs e
      cases s with
      | zero => exact r.first (by omega) (by show f (seat n (2*0+2)) = 1; rw [even]; exact e)
      | succ s => exact (flagF s (by omega) e).1

theorem legal_good (h : 2 ≤ n) : (witnessed n).Legal p ↔ Good wit (2*n-2) (line p) :=
  (legal_rule h).trans ((rule_ok h).trans (ok_good _))

theorem slide_line : (∃ i, Slide i p q) ↔ Near (2*n-2) (line p) (line q) := by
  rw [slide_near]
  constructor
  · intro ⟨i,hi,one,rest⟩
    refine ⟨turn n i,turn_lt hi,?_,?_⟩
    · show ext q (seat n (turn n i)) = ext p (seat n (turn n i)) + 1 ∨
        ext p (seat n (turn n i)) = ext q (seat n (turn n i)) + 1
      rw [seat_turn]; exact one
    · intro j hj ne
      exact rest (seat n j) (seat_lt hj) fun e => ne (by rw [← e, turn_seat hj])
  · intro ⟨i,hi,one,rest⟩
    refine ⟨seat n i,seat_lt hi,one,?_⟩
    intro j hj ne
    have := rest (turn n j) (turn_lt hj) fun e => ne (by rw [← e, seat_turn])
    have : ext q (seat n (turn n j)) = ext p (seat n (turn n j)) := this
    rwa [seat_turn] at this

/-- The number of a pose of the rings with witnesses on their track. -/
def place (p : Fin (2*n-2) → Nat) : Nat := num wit (2*n-2) (line p)

theorem span_all (h : 2 ≤ n) : span wit (2*n-2) + 6 = 3 * 2^n := by
  obtain ⟨m,hm⟩ : ∃ m, n = m + 2 := ⟨n-2,by omega⟩
  subst hm
  have := span_wit m
  have e : 2*(m+2)-2 = 2*m+2 := by omega
  rw [e, this, Nat.pow_succ, Nat.pow_succ]
  omega

/-- **The rings with witnesses have a single track.** It has 3*2^n-5 poses. -/
theorem witnessed_path (n : Nat) (h : 2 ≤ n) :
    Track (witnessed n) (place (n := n)) (3 * 2^n - 5) := by
  have sp := span_all h
  refine ⟨?_,?_,?_,?_⟩
  · intro p _
    have := num_le (k := wit) (line p) (2*n-2)
    unfold place
    omega
  · intro p q lp lq e
    funext i
    have := num_inj _ ((legal_good h).1 lp) ((legal_good h).1 lq) e (turn n i.val) (turn_lt i.isLt)
    have : ext p (seat n (turn n i.val)) = ext q (seat n (turn n i.val)) := this
    rwa [seat_turn, ext_fin, ext_fin] at this
  · intro r hr
    obtain ⟨f,a,e⟩ := num_onto (k := wit) (by decide) (2*n-2) r (by omega)
    have same : ∀ j, j < 2*n-2 → f j = line (fun i : Fin (2*n-2) => f (turn n i.val)) j := by
      intro j hj
      unfold line
      rw [ext_lt _ (seat_lt hj)]
      show f j = f (turn n (seat n j))
      rw [turn_seat hj]
    exact ⟨fun i => f (turn n i.val),(legal_good h).2 (good_same _ same a),
      (num_same _ same).symm.trans e⟩
  · intro p q lp lq
    rw [slide_line]
    exact ⟨near_num _ ((legal_good h).1 lp) ((legal_good h).1 lq),
      num_near _ ((legal_good h).1 lp) ((legal_good h).1 lq)⟩

theorem start_legal (n : Nat) : (witnessed n).Legal (allOut (2*n-2)) := by
  refine ⟨fun i => Nat.zero_le _,?_⟩
  intro i j _ e
  exact absurd e (by unfold allOut; omega)

theorem onlyLast_legal (n : Nat) : (witnessed n).Legal (onlyLast n) := by
  constructor
  · intro i
    show (if i.val + 1 = n then 2 else 0) ≤ if i.val < n then 2 else 1
    split
    · rw [if_pos (by omega)]; exact Nat.le_refl 2
    · exact Nat.zero_le _
  · intro i j _ e
    have : (if i.val + 1 = n then 2 else 0) = 1 := e
    split at this <;> omega

theorem place_start (h : 2 ≤ n) : place (allOut (2*n-2)) = n - 2 := by
  have : place (allOut (2*n-2)) = num wit (2*n-2) (fun _ => 0) :=
    num_same _ fun j hj => by unfold line; rw [ext_lt _ (seat_lt hj)]; rfl
  rw [this, show 2*n-2 = 2*(n-2)+2 by omega]
  exact (num_zeros (n-2)).2

theorem place_goal (h : 2 ≤ n) : place (onlyLast n) + (n - 2) + 6 = 3 * 2^n := by
  rw [← span_all h]
  have l : ∀ j, j < 2*n-2 → line (onlyLast n) j = if j = 2*(n-2)+1 then 2 else 0 := by
    intro j hj
    unfold line
    rw [ext_lt _ (seat_lt hj)]
    show (if seat n j + 1 = n then 2 else 0) = _
    by_cases c : j = 2*(n-2)+1
    · rw [if_pos c, seat_odd c, if_pos (by omega)]
    · rw [if_neg c, if_neg]
      intro k
      apply c
      have t := turn_seat hj
      rw [show seat n j = n - 1 by omega] at t
      unfold turn at t
      rw [if_neg (by omega), if_pos (by omega)] at t
      omega
  have z : num wit (2*(n-2)+1) (line (onlyLast n)) = n - 2 :=
    (num_same _ fun j hj => by rw [l j (by omega), if_neg (by omega)]).trans (num_zeros (n-2)).1
  have e : 2*n-2 = 2*(n-2)+1+1 := by omega
  have v := l (2*(n-2)+1) (by omega)
  rw [if_pos rfl] at v
  have b := num_le (k := wit) (line (onlyLast n)) (2*(n-2)+1)
  have w : wit (2*(n-2)+1) = false := wit_no (by omega)
  have c : num wit (2*(n-2)+1+1) (line (onlyLast n)) =
      2 * span wit (2*(n-2)+1) + 2 - num wit (2*(n-2)+1) (line (onlyLast n)) := by
    rw [num, w, v]; rfl
  have d : span wit (2*(n-2)+1+1) = 2 * span wit (2*(n-2)+1) + 2 := by rw [span, w]; rfl
  unfold place
  rw [e, c, d, z]
  omega

/-- Every bar touches at most four others. -/
theorem witnessed_touch (n : Nat) (i : Fin (2*n-2)) :
    ∃ l : List (Fin (2*n-2)), l.length ≤ 4 ∧ ∀ j, Touch (witnessed n) i j → j ∈ l := by
  have hi := i.isLt
  have pick : ∀ a b c d : Nat, (∀ j : Fin (2*n-2), Touch (witnessed n) i j →
      j.val = a ∨ j.val = b ∨ j.val = c ∨ j.val = d) →
      ∃ l : List (Fin (2*n-2)), l.length ≤ 4 ∧ ∀ j, Touch (witnessed n) i j → j ∈ l := by
    intro a b c d h
    have m : ∀ x, x % (2*n-2) < 2*n-2 := fun x => Nat.mod_lt _ (by omega)
    refine ⟨[⟨a % (2*n-2),m a⟩,⟨b % (2*n-2),m b⟩,⟨c % (2*n-2),m c⟩,⟨d % (2*n-2),m d⟩],
      Nat.le_refl 4,?_⟩
    intro j t
    have e : ∀ x, j.val = x → j = ⟨x % (2*n-2),m x⟩ := fun x k =>
      Fin.ext (by show j.val = x % (2*n-2); rw [← k, Nat.mod_eq_of_lt j.isLt])
    rcases h j t with k | k | k | k
    · rw [e a k]; simp
    · rw [e b k]; simp
    · rw [e c k]; simp
    · rw [e d k]; simp
  by_cases r : i.val < n
  · refine pick (i.val-1) (i.val+1) (n+i.val-2) (n+i.val) ?_
    intro j ⟨_,a,b,_,_,no⟩
    apply Classical.byContradiction
    intro far
    apply no
    constructor
    · intro _
      exact ⟨fun _ => ⟨fun _ => by omega,fun _ _ => by omega⟩,fun _ => by omega⟩
    · intro _
      exact ⟨fun _ => ⟨fun _ => by omega,fun _ _ => by omega⟩,
        fun _ => ⟨fun _ => by omega,fun _ _ => by omega⟩⟩
  · refine pick (i.val-1) (i.val+1) (i.val-n) (i.val-n+2) ?_
    intro j ⟨_,a,b,_,_,no⟩
    apply Classical.byContradiction
    intro far
    apply no
    constructor
    · intro _
      exact ⟨fun _ => by omega,fun _ => ⟨fun _ => by omega,fun _ _ => by omega⟩⟩
    · intro _
      exact ⟨fun _ => ⟨fun _ => by omega,fun _ _ => by omega⟩,
        fun _ => ⟨fun _ => by omega,fun _ _ => by omega⟩⟩

theorem pow_big : ∀ n, n < 2^n
  | 0 => by decide
  | n+1 => by have := pow_big n; rw [Nat.pow_succ]; omega

/-- **Three places and at most four contacts.** For n ≥ 2 this machine has 2n-2 bars, every bar has
at most three places and touches at most four others, and the shortest play from everything at 0
to only ring n in has exactly 3*2^n-2n-2 moves. -/
theorem four_contacts (n : Nat) (h : 2 ≤ n) :
    (∀ i, (witnessed n).top i + 1 ≤ 3) ∧
    (∀ i, ∃ l : List (Fin (2*n-2)), l.length ≤ 4 ∧ ∀ j, Touch (witnessed n) i j → j ∈ l) ∧
    (witnessed n).Legal (allOut (2*n-2)) ∧ (witnessed n).Legal (onlyLast n) ∧
    Distance (witnessed n) (allOut (2*n-2)) (onlyLast n) (3 * 2^n - 2*n - 2) := by
  have a := place_start h
  have b := place_goal h
  have big : 2*n + 2 ≤ 3 * 2^n := by
    have := pow_big n
    have : 2^2 ≤ 2^n := Nat.pow_le_pow_right (by decide) h
    omega
  refine ⟨?_,witnessed_touch n,start_legal n,onlyLast_legal n,?_⟩
  · intro i
    show (if i.val < n then 2 else 1) + 1 ≤ 3
    split <;> omega
  · have := (witnessed_path n h).distance (start_legal n) (onlyLast_legal n) (by omega)
    rwa [show place (onlyLast n) - place (allOut (2*n-2)) = 3 * 2^n - 2*n - 2 by omega] at this

end

/-! ## Theorem 3: one more bar -/

section
universe u
variable {n : Nat}

/-- The machine `M` with one more bar in front, which has the places 0 to k-1. At the places
1, 5, 9, ... it wants every old bar to stand as in `t`, at the places 3, 7, 11, ... as in `s`. -/
def gate (M : Machine (Fin n)) (s t : Fin n → Nat) (k : Nat) : Machine (Fin (n+1)) where
  top := Fin.cases (k-1) M.top
  ok i j a b := Fin.cases (motive := fun _ => Prop)
    (Fin.cases (motive := fun _ => Prop) True
      (fun j => (a % 4 = 1 → b = t j) ∧ (a % 4 = 3 → b = s j)) j)
    (fun i => Fin.cases (motive := fun _ => Prop) True (fun j => M.ok i j a b) j) i

/-- The old bars of a pose. -/
def rest (P : Fin (n+1) → Nat) : Fin n → Nat := fun i => P i.succ

/-- The pose with the new bar at `z` and the old bars as in `x`. -/
def join (z : Nat) (x : Fin n → Nat) : Fin (n+1) → Nat := Fin.cases z x

variable {M : Machine (Fin n)} {s t x y : Fin n → Nat} {k D m z : Nat} {P Q : Fin (n+1) → Nat}

theorem gate_legal : (gate M s t k).Legal P ↔ P 0 ≤ k - 1 ∧ M.Legal (rest P) ∧
    (P 0 % 4 = 1 → rest P = t) ∧ (P 0 % 4 = 3 → rest P = s) := by
  constructor
  · intro l
    refine ⟨l.low 0,⟨fun i => l.low i.succ,fun i j ne => ?_⟩,fun e => ?_,fun e => ?_⟩
    · exact l.fit i.succ j.succ fun e => ne (Fin.succ_inj.1 e)
    · funext j
      exact (l.fit 0 j.succ (Fin.succ_ne_zero j).symm).1 e
    · funext j
      exact (l.fit 0 j.succ (Fin.succ_ne_zero j).symm).2 e
  · intro ⟨a,b,c,d⟩
    constructor
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact a
      · exact b.low i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro ne; exact absurd rfl ne
      · intro _; exact ⟨fun e => congrFun (c e) j,fun e => congrFun (d e) j⟩
      · intro _; exact trivial
      · intro ne; exact b.fit i j fun e => ne (congrArg Fin.succ e)

theorem slide_cases {i : Fin (n+1)} (h : Slide i P Q) :
    (rest Q = rest P ∧ (Q 0 = P 0 + 1 ∨ P 0 = Q 0 + 1)) ∨ (Q 0 = P 0 ∧ ∃ i, Slide i (rest P) (rest Q)) := by
  revert h
  refine Fin.cases ?_ (fun i => ?_) i
  · intro h
    exact .inl ⟨funext fun j => h.rest j.succ (Fin.succ_ne_zero j),h.one⟩
  · intro h
    exact .inr ⟨h.rest 0 (Fin.succ_ne_zero i).symm,i,h.one,
      fun j ne => h.rest j.succ fun e => ne (Fin.succ_inj.1 e)⟩

/-- Where the old bars stand when the new bar arrives at place `2j`. -/
def post (s t : Fin n → Nat) (j : Nat) : Fin n → Nat := if j % 2 = 0 then s else t

theorem post_odd (l : (gate M s t k).Legal P) (o : P 0 % 2 = 1) : rest P = post s t (P 0 / 2 + 1) := by
  have h := (gate_legal.1 l).2.2
  unfold post
  split
  · exact h.2 (by omega)
  · exact h.1 (by omega)

theorem post_play (d : Distance M s t D) (j : Nat) : Moves M (post s t j) D (post s t (j+1)) := by
  unfold post
  split
  · rw [if_neg (by omega)]; exact d.1
  · rw [if_pos (by omega)]; exact d.1.back

theorem post_least (d : Distance M s t D) (j : Nat) (h : Moves M (post s t j) m (post s t (j+1))) :
    D ≤ m := by
  unfold post at h
  split at h
  · rw [if_neg (by omega)] at h; exact d.2 _ h
  · rw [if_pos (by omega)] at h; exact d.2 _ h.back

/-- What `m` moves from the start can reach at most. -/
def Reached (M : Machine (Fin n)) (s t : Fin n → Nat) (D m : Nat) (P : Fin (n+1) → Nat) : Prop :=
  (P 0 % 2 = 0 → ∃ r, Moves M (post s t (P 0 / 2)) r (rest P) ∧ P 0 / 2 * (D+2) + r ≤ m) ∧
  (P 0 % 2 = 1 → P 0 / 2 * (D+2) + D + 1 ≤ m)

theorem reached_step (d : Distance M s t D) (lp : (gate M s t k).Legal P)
    (lq : (gate M s t k).Legal Q) {i : Fin (n+1)} (h : Slide i P Q) (r : Reached M s t D m P) :
    Reached M s t D (m+1) Q := by
  rcases slide_cases h with ⟨same,one⟩ | ⟨same,i,sl⟩
  · by_cases e : P 0 % 2 = 0
    · obtain ⟨c,play,le⟩ := r.1 e
      refine ⟨fun o => by omega,fun o => ?_⟩
      rcases one with one | one
      · have f : Q 0 / 2 = P 0 / 2 := by omega
        have g := post_odd lq o
        rw [f, same] at g
        rw [g] at play
        have := post_least d _ play
        rw [f]; omega
      · have f : P 0 / 2 = Q 0 / 2 + 1 := by omega
        rw [f, Nat.succ_mul] at le
        omega
    · have le := r.2 (by omega)
      have g := post_odd lp (by omega)
      refine ⟨fun o => ?_,fun o => by omega⟩
      rcases one with one | one
      · have f : Q 0 / 2 = P 0 / 2 + 1 := by omega
        refine ⟨0,?_,?_⟩
        · rw [f, same, g]; exact .stop _
        · rw [f, Nat.succ_mul]; omega
      · have f : Q 0 / 2 = P 0 / 2 := by omega
        refine ⟨D,?_,?_⟩
        · rw [f, same, g]; exact post_play d _
        · rw [f]; omega
  · by_cases e : P 0 % 2 = 0
    · obtain ⟨c,play,le⟩ := r.1 e
      refine ⟨fun _ => ⟨c+1,?_,by rw [same]; omega⟩,fun o => by omega⟩
      rw [same]
      exact play.join (.slide (gate_legal.1 lp).2.1 (gate_legal.1 lq).2.1 sl (.stop _))
    · have a := post_odd lp (by omega)
      have b := post_odd lq (by omega)
      have := congrFun (a.trans (same ▸ b.symm)) i
      have := sl.one
      omega

theorem reached_play (d : Distance M s t D) (h : Moves (gate M s t k) P m Q) :
    ∀ c, Reached M s t D c P → Reached M s t D (c+m) Q := by
  induction h with
  | stop => exact fun c r => r
  | slide lp lq sl _ ih =>
    intro c r
    have := ih (c+1) (reached_step d lp lq sl r)
    rwa [Nat.add_right_comm] at this

theorem join_legal (e : z % 2 = 0) (le : z ≤ k - 1) (l : M.Legal x) :
    (gate M s t k).Legal (join z x) :=
  gate_legal.2 ⟨le,l,fun o => by have o : z % 4 = 1 := o; omega,
    fun o => by have o : z % 4 = 3 := o; omega⟩

theorem join_odd {j : Nat} (le : 2*j+1 ≤ k - 1) (l : M.Legal (post s t (j+1))) :
    (gate M s t k).Legal (join (2*j+1) (post s t (j+1))) := by
  refine gate_legal.2 ⟨le,l,fun o => ?_,fun o => ?_⟩
  · have o : (2*j+1) % 4 = 1 := o
    show post s t (j+1) = t
    unfold post; rw [if_neg (by omega)]
  · have o : (2*j+1) % 4 = 3 := o
    show post s t (j+1) = s
    unfold post; rw [if_pos (by omega)]

theorem join_play (e : z % 2 = 0) (le : z ≤ k - 1) (h : Moves M x m y) :
    Moves (gate M s t k) (join z x) m (join z y) := by
  induction h with
  | stop => exact .stop _
  | @slide p q r i m lp lq sl _ ih =>
    refine .slide (i := i.succ) (join_legal e le lp) (join_legal e le lq) ⟨sl.one,?_⟩ ih
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro ne; exact sl.rest j fun e => ne (congrArg Fin.succ e)

theorem join_turn {a b : Nat} (h : b = a + 1) : Slide 0 (join a x) (join b x) := by
  refine ⟨.inl h,fun j => ?_⟩
  refine Fin.cases ?_ (fun j => ?_) j
  · intro ne; exact absurd rfl ne
  · intro _; rfl

theorem post_legal (ls : M.Legal s) (lt : M.Legal t) (j : Nat) : M.Legal (post s t j) := by
  unfold post; split
  · exact ls
  · exact lt

theorem climb (ls : M.Legal s) (lt : M.Legal t) (d : Distance M s t D) : ∀ j, 2*j ≤ k - 1 →
    Moves (gate M s t k) (join 0 s) (j*(D+2)) (join (2*j) (post s t j))
  | 0, _ => by rw [Nat.zero_mul]; exact .stop _
  | j+1, h => by
    have l := post_legal ls lt (j+1)
    have a := climb ls lt d j (by omega)
    have b := join_play (s := s) (t := t) (k := k) (z := 2*j) (by omega) (by omega) (post_play d j)
    have o := join_odd (M := M) (s := s) (t := t) (k := k) (j := j) (by omega) l
    have c := Moves.slide (join_legal (s := s) (t := t) (by omega) (by omega) l) o
      (join_turn rfl) (.slide o (join_legal (by omega) h l) (join_turn rfl) (.stop _))
    have := (a.join b).join c
    rwa [show j*(D+2) + D + (0+1+1) = (j+1)*(D+2) by rw [Nat.succ_mul]; omega] at this

/-- k/2, rounded up. -/
def half (k : Nat) : Nat := (k+1)/2

/-- **One more bar.** Let two poses of a machine be `D` moves apart. Then one more bar with `k`
places gives a machine with two poses that are exactly ceil(k/2)(D+2)-2 moves apart. -/
theorem one_more_bar (M : Machine (Fin n)) (s t : Fin n → Nat) (k D : Nat) (hk : 1 ≤ k)
    (ls : M.Legal s) (lt : M.Legal t) (d : Distance M s t D) :
    ∃ (N : Machine (Fin (n+1))) (p q : Fin (n+1) → Nat),
      N.top 0 + 1 = k ∧ (∀ i : Fin n, N.top i.succ = M.top i) ∧ N.Legal p ∧ N.Legal q ∧
      Distance N p q (half k * (D+2) - 2) := by
  have hh : half k = half k - 1 + 1 := by unfold half; omega
  have le : 2 * (half k - 1) ≤ k - 1 := by unfold half; omega
  have sum : half k * (D+2) - 2 = (half k - 1) * (D+2) + D := by
    rw [hh, Nat.succ_mul]; rfl
  refine ⟨gate M s t k,join 0 s,join (2 * (half k - 1)) (post s t (half k - 1 + 1)),?_,fun _ => rfl,
    join_legal rfl (by omega) ls,join_legal (by omega) le (post_legal ls lt _),?_,?_⟩
  · show k - 1 + 1 = k; omega
  · rw [sum]
    exact (climb ls lt d _ le).join (join_play (by omega) le (post_play d _))
  · intro m h
    have start : Reached M s t D 0 (join 0 s) :=
      ⟨fun _ => ⟨0,by show Moves M (if 0 / 2 % 2 = 0 then s else t) 0 s; rw [if_pos (by decide)]; exact .stop s,by show 0 / 2 * (D+2) + 0 ≤ 0; simp⟩,
        fun o => absurd (show 0 % 2 = 1 from o) (by decide)⟩
    obtain ⟨r,play,b⟩ := (reached_play d h 0 start).1 (by show 2 * (half k - 1) % 2 = 0; omega)
    have e : 2 * (half k - 1) / 2 = half k - 1 := by omega
    have b : 2 * (half k - 1) / 2 * (D+2) + r ≤ 0 + m := b
    have play : Moves M (post s t (2 * (half k - 1) / 2)) r (post s t (half k - 1 + 1)) := play
    rw [e] at b play
    have := post_least d _ play
    rw [sum]; omega

end

/-! ## The largest distance for n bars of k places -/

section
variable {n : Nat}

/-- `d` is the largest distance between two connected poses over all machines with `n` bars of
`k` places. This is the number D_k(n). -/
def Longest (k n d : Nat) : Prop :=
  (∃ (M : Machine (Fin n)) (p q : Fin n → Nat), (∀ i, M.top i + 1 = k) ∧ M.Legal p ∧ M.Legal q ∧
    Distance M p q d) ∧
  ∀ (M : Machine (Fin n)) (p q : Fin n → Nat) (e : Nat), (∀ i, M.top i + 1 = k) → M.Legal p →
    M.Legal q → Distance M p q e → e ≤ d

/-- There is no room for more than `b` different numbers below `b`. -/
theorem room : ∀ (a b : Nat) (f : Nat → Nat), (∀ i, i < a → f i < b) →
    (∀ i j, i < j → j < a → f i ≠ f j) → a ≤ b
  | 0, _, _, _, _ => Nat.zero_le _
  | a+1, 0, _, small, _ => absurd (small 0 (Nat.succ_pos a)) (Nat.not_lt_zero _)
  | a+1, b+1, f, small, inj => by
    refine Nat.succ_le_succ (room a b (fun i => if f i = b then f a else f i) ?_ ?_)
    · intro i hi
      have := small i (by omega); have := small a (by omega); have := inj i a hi (by omega)
      show (if f i = b then f a else f i) < b
      split <;> omega
    · intro i j hi hj
      have := inj i j hi (by omega); have := inj i a (by omega) (by omega)
      have := inj j a hj (by omega)
      show (if f i = b then f a else f i) ≠ if f j = b then f a else f j
      split <;> split <;> omega

/-- The places of the first `n` bars read as one number with base `k`. -/
def code (k : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => code k n f * k + f n

theorem code_lt {k : Nat} {f : Nat → Nat} : ∀ n, (∀ i, i < n → f i < k) → code k n f < k^n
  | 0, _ => by show 0 < 1; omega
  | n+1, h => by
    have ih := code_lt n fun i hi => h i (by omega)
    have l := h n (by omega)
    have := Nat.mul_le_mul_right k (show code k n f + 1 ≤ k^n from ih)
    rw [Nat.succ_mul] at this
    rw [code, Nat.pow_succ]
    omega

theorem code_inj {k : Nat} {f g : Nat → Nat} : ∀ n, (∀ i, i < n → f i < k) → (∀ i, i < n → g i < k) →
    code k n f = code k n g → ∀ i, i < n → f i = g i
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n+1, a, b, e, i, hi => by
    have x := a n (by omega); have y := b n (by omega)
    rw [code, code] at e
    have l : f n = g n := by
      have := congrArg (· % k) e
      simpa [Nat.add_mod, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt y] using this
    have u : code k n f = code k n g := by
      rw [l] at e
      exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel e)
    by_cases c : i = n
    · rw [c]; exact l
    · exact code_inj n (fun i hi => a i (by omega)) (fun i hi => b i (by omega)) u i (by omega)

/-- A play can be cut after any number of moves. -/
theorem cut {M : Machine (Fin n)} {p q : Fin n → Nat} {m : Nat} (h : Moves M p m q) :
    M.Legal p → ∀ i, i ≤ m → ∃ r, M.Legal r ∧ Moves M p i r ∧ Moves M r (m-i) q := by
  induction h with
  | stop p => intro l i hi; exact ⟨p,l,by rw [Nat.le_zero.1 hi]; exact .stop p,by
      rw [Nat.zero_sub]; exact .stop p⟩
  | @slide p t q j m lp lt s rest ih =>
    intro _ i hi
    cases i with
    | zero => exact ⟨p,lp,.stop p,.slide lp lt s rest⟩
    | succ i =>
      obtain ⟨r,lr,a,b⟩ := ih lt i (by omega)
      exact ⟨r,lr,.slide lp lt s a,by rw [Nat.succ_sub_succ]; exact b⟩

/-- A shortest play never returns to a pose, so it has fewer moves than there are poses. -/
theorem short {M : Machine (Fin n)} {p q : Fin n → Nat} {k e : Nat} (top : ∀ i, M.top i + 1 = k)
    (lp : M.Legal p) (d : Distance M p q e) : e < k^n := by
  have pick : ∀ i, ∃ r, i ≤ e → M.Legal r ∧ Moves M p i r ∧ Moves M r (e-i) q := by
    intro i
    by_cases h : i ≤ e
    · obtain ⟨r,h⟩ := cut d.1 lp i h; exact ⟨r,fun _ => h⟩
    · exact ⟨p,fun k => absurd k h⟩
  have small : ∀ {r : Fin n → Nat}, M.Legal r → ∀ i, i < n → ext r i < k := by
    intro r l i hi
    have := l.low ⟨i,hi⟩; have := top ⟨i,hi⟩
    rw [ext_lt r hi]; omega
  refine room (e+1) (k^n) (fun i => code k n (ext (Classical.choose (pick i)))) ?_ ?_
  · intro i hi
    exact code_lt n (small (Classical.choose_spec (pick i) (by omega)).1)
  · intro i j hi hj same
    have a := Classical.choose_spec (pick i) (by omega)
    have b := Classical.choose_spec (pick j) (by omega)
    have eq : Classical.choose (pick i) = Classical.choose (pick j) := by
      funext x
      have := code_inj n (small a.1) (small b.1) same x.val x.isLt
      rwa [ext_fin, ext_fin] at this
    rw [eq] at a
    have := d.2 _ (a.2.1.join b.2.2)
    omega

/-- The machine without any condition. -/
def free (k n : Nat) : Machine (Fin n) where
  top _ := k - 1
  ok _ _ _ _ := True

/-- The largest distance D_k(n) exists, and it is below k^n. -/
theorem longest_exists (k n : Nat) (hk : 1 ≤ k) : ∃ d, Longest k n d ∧ d < k^n := by
  have top : ∀ i, (free k n).top i + 1 = k := fun _ => by show k - 1 + 1 = k; omega
  have lo : (free k n).Legal (fun _ => 0) := ⟨fun _ => Nat.zero_le _,fun _ _ _ => trivial⟩
  have climb : ∀ b, (∀ (M : Machine (Fin n)) (p q : Fin n → Nat) (e : Nat), (∀ i, M.top i + 1 = k) →
      M.Legal p → M.Legal q → Distance M p q e → e ≤ b) → ∃ d, Longest k n d := by
    intro b
    induction b with
    | zero =>
      intro h
      exact ⟨0,⟨free k n,_,_,top,lo,lo,.stop _,fun _ _ => Nat.zero_le _⟩,h⟩
    | succ b ih =>
      intro h
      by_cases c : ∃ (M : Machine (Fin n)) (p q : Fin n → Nat), (∀ i, M.top i + 1 = k) ∧ M.Legal p ∧
          M.Legal q ∧ Distance M p q (b+1)
      · exact ⟨b+1,c,h⟩
      · refine ih fun M p q e a lp lq d => ?_
        have := h M p q e a lp lq d
        by_cases x : e = b+1
        · subst x; exact absurd ⟨M,p,q,a,lp,lq,d⟩ c
        · omega
  obtain ⟨d,h⟩ := climb (k^n) fun M p q e a lp _ d => Nat.le_of_lt (short a lp d)
  obtain ⟨M,p,q,a,lp,_,x⟩ := h.1
  exact ⟨d,h,short a lp x⟩

/-- **Theorem 3.** D_k(n+1)+2 ≥ ceil(k/2)(D_k(n)+2). -/
theorem longest_step {k n d e : Nat} (hk : 1 ≤ k) (a : Longest k n d) (b : Longest k (n+1) e) :
    half k * (d+2) ≤ e + 2 := by
  obtain ⟨M,s,t,top,ls,lt,dist⟩ := a.1
  obtain ⟨N,p,q,x,y,lp,lq,z⟩ := one_more_bar M s t k d hk ls lt dist
  have := b.2 N p q _ (by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact x
    · rw [y]; exact top i) lp lq z
  omega

/-- D_k(n+m)+2 ≥ ceil(k/2)^m (D_k(n)+2). For three places this is D_3(n+m) ≥ 2^m(D_3(n)+2)-2. -/
theorem longest_steps {k n d : Nat} (hk : 1 ≤ k) (a : Longest k n d) : ∀ m e, Longest k (n+m) e →
    half k ^ m * (d+2) ≤ e + 2
  | 0, e, b => by
    have := b.2; obtain ⟨M,s,t,top,ls,lt,dist⟩ := a.1
    have := b.2 M s t d top ls lt dist
    rw [Nat.pow_zero]; omega
  | m+1, e, b => by
    obtain ⟨c,h,_⟩ := longest_exists k (n+m) hk
    have ih := longest_steps hk a m c h
    have := longest_step hk h b
    have := Nat.mul_le_mul_left (half k) ih
    rw [Nat.pow_succ, Nat.mul_comm (half k ^ m), Nat.mul_assoc]
    omega

/-- A machine for the corollary: `n` bars with `k` places each and two poses whose distance is
exactly 2*ceil(k/2)^n-2. -/
theorem long_machine (k : Nat) (hk : 1 ≤ k) : ∀ n, ∃ (M : Machine (Fin n)) (p q : Fin n → Nat),
    (∀ i, M.top i + 1 = k) ∧ M.Legal p ∧ M.Legal q ∧ Distance M p q (2 * half k ^ n - 2)
  | 0 => ⟨free k 0,fun _ => 0,fun _ => 0,fun i => i.elim0,⟨fun i => i.elim0,fun i => i.elim0⟩,
      ⟨fun i => i.elim0,fun i => i.elim0⟩,.stop _,fun _ _ => Nat.zero_le _⟩
  | n+1 => by
    obtain ⟨M,s,t,top,ls,lt,d⟩ := long_machine k hk n
    obtain ⟨N,p,q,x,y,lp,lq,z⟩ := one_more_bar M s t k _ hk ls lt d
    refine ⟨N,p,q,?_,lp,lq,?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact x
      · rw [y]; exact top i
    · have pos : 0 < half k ^ n := Nat.pos_pow_of_pos n (by unfold half; omega)
      have e : half k * (2 * half k ^ n - 2 + 2) - 2 = 2 * half k ^ (n+1) - 2 := by
        rw [show 2 * half k ^ n - 2 + 2 = 2 * half k ^ n by omega, Nat.pow_succ,
          Nat.mul_left_comm, Nat.mul_comm (half k)]
      rwa [e] at z

/-- **Corollary.** D_k(n) ≥ 2*ceil(k/2)^n-2 for every n. -/
theorem longest_lower {k n d : Nat} (hk : 1 ≤ k) (a : Longest k n d) : 2 * half k ^ n - 2 ≤ d := by
  obtain ⟨M,p,q,top,lp,lq,z⟩ := long_machine k hk n
  exact a.2 M p q _ top lp lq z

end

/-! ## Theorem 8: dead ends -/

section
universe u

/-! ### Trees -/

variable {I : Type u}

/-- One move between two legal poses. -/
def Step (M : Machine I) (p q : I → Nat) : Prop := M.Legal p ∧ M.Legal q ∧ ∃ i, Slide i p q

/-- The legal poses form a tree: there is a legal pose, every legal pose can be reached from every
other, and a play `w 0, w 1, ..., w m` that never takes back the last move does not return to its
start. -/
def Tree (M : Machine I) : Prop :=
  (∃ p, M.Legal p) ∧ (∀ p q, M.Legal p → M.Legal q → Steps M p q) ∧
  ∀ (m : Nat) (w : Nat → I → Nat), 0 < m → (∀ i, i < m → Step M (w i) (w (i+1))) →
    (∀ i, i + 2 ≤ m → w (i+2) ≠ w i) → w m ≠ w 0

/-- A height on the legal poses: every move goes one up or one down, every pose except the lowest
one has exactly one move down. -/
structure Rooted (M : Machine I) (h : (I → Nat) → Nat) : Prop where
  unit : ∀ {p q}, Step M p q → h q = h p + 1 ∨ h p = h q + 1
  one : ∀ {p a b}, Step M p a → Step M p b → h a < h p → h b < h p → a = b
  down : ∀ {p}, M.Legal p → 0 < h p → ∃ q, Step M p q ∧ h q < h p
  root : ∀ {p q}, M.Legal p → M.Legal q → h p = 0 → h q = 0 → p = q

variable {M : Machine I} {h : (I → Nat) → Nat}

theorem Step.back {p q : I → Nat} (s : Step M p q) : Step M q p :=
  ⟨s.2.1,s.1,s.2.2.elim fun i k => ⟨i,k.back⟩⟩

theorem Rooted.fall (R : Rooted M h) : ∀ n p, M.Legal p → h p = n →
    ∃ r, M.Legal r ∧ h r = 0 ∧ ∃ m, Moves M p m r
  | 0, p, lp, e => ⟨p,lp,e,0,.stop p⟩
  | n+1, p, lp, e => by
    obtain ⟨q,s,lt⟩ := R.down lp (by omega)
    have := R.unit s
    obtain ⟨r,lr,z,m,a⟩ := R.fall n q s.2.1 (by omega)
    obtain ⟨i,k⟩ := s.2.2
    exact ⟨r,lr,z,m+1,.slide lp s.2.1 k a⟩

theorem Rooted.climbs (R : Rooted M h) {m : Nat} {w : Nat → I → Nat}
    (st : ∀ i, i < m → Step M (w i) (w (i+1))) (nb : ∀ i, i + 2 ≤ m → w (i+2) ≠ w i)
    (m0 : 0 < m) (up : h (w 0) < h (w 1)) : ∀ i, i < m → h (w i) < h (w (i+1))
  | 0, _ => up
  | i+1, hi => by
    have ih := R.climbs st nb m0 up i (by omega)
    have a := st (i+1) hi
    rcases R.unit a with k | k
    · omega
    · exact absurd (R.one a (st i (by omega)).back (by omega) ih) (nb i (by omega))

theorem Rooted.open (R : Rooted M h) : ∀ (b m : Nat) (w : Nat → I → Nat), m ≤ b → 0 < m →
    (∀ i, i < m → Step M (w i) (w (i+1))) → (∀ i, i + 2 ≤ m → w (i+2) ≠ w i) → w m ≠ w 0
  | 0, m, _, a, b, _, _ => by omega
  | b+1, m, w, le, m0, st, nb => by
    intro close
    have grow : ∀ (v : Nat → I → Nat), (∀ i, i < m → Step M (v i) (v (i+1))) →
        (∀ i, i + 2 ≤ m → v (i+2) ≠ v i) → v m = v 0 → h (v 1) < h (v 0) := by
      intro v st nb close
      have k : h (v 1) = h (v 0) + 1 ∨ h (v 0) = h (v 1) + 1 := R.unit (st 0 m0)
      rcases k with k | k
      · have c := R.climbs st nb m0 (by omega)
        have more : ∀ i, i ≤ m → h (v 0) + i ≤ h (v i) := by
          intro i
          induction i with
          | zero => intro _; exact Nat.le_refl _
          | succ i ih => intro hi; have := ih (by omega); have := c i (by omega); omega
        have := more m (Nat.le_refl m)
        rw [close] at this; omega
      · omega
    have a := grow w st nb close
    have b' := grow (fun i => w (m-i)) (by
      intro i hi
      have := (st (m-(i+1)) (by omega)).back
      rwa [show m-(i+1)+1 = m-i by omega] at this) (by
      intro i hi e
      apply nb (m-(i+2)) (by omega)
      rw [show m-(i+2)+2 = m-i by omega]
      exact e.symm) (by show w (m-m) = w (m-0); rw [Nat.sub_self]; exact close.symm)
    have b' : h (w (m-1)) < h (w m) := b'
    have last := (st (m-1) (by omega)).back
    rw [show m-1+1 = m by omega] at last
    rw [close] at last b'
    have eq := R.one last (st 0 m0) b' a
    have big : 3 ≤ m := by
      by_cases m1 : m = 1
      · subst m1; have := congrArg h close; omega
      · by_cases m2 : m = 2
        · subst m2; exact absurd close (nb 0 (by omega))
        · omega
    refine R.open b (m-2) (fun i => w (i+1)) (by omega) (by omega) ?_ ?_ ?_
    · intro i hi; exact st (i+1) (by omega)
    · intro i hi; exact nb (i+1) (by omega)
    · show w (m-2+1) = w (0+1)
      rw [show m-2+1 = m-1 by omega]; exact eq

theorem Rooted.tree (R : Rooted M h) (some : ∃ p, M.Legal p) : Tree M := by
  refine ⟨some,?_,fun m w => R.open m m w (Nat.le_refl m)⟩
  intro p q lp lq
  obtain ⟨r,lr,z,m,a⟩ := R.fall _ p lp rfl
  obtain ⟨s,ls,y,k,b⟩ := R.fall _ q lq rfl
  rw [R.root ls lr y z] at b
  exact steps_moves.2 ⟨_,a.join b.back⟩

end

section

/-! ### Rings with side bars -/

/-- The rings of Theorem 2 on the bars 0 to n-1 and `m` further bars with three places. The rule
`C t a j b` says that side bar `t` at `a` and ring `j` at `b` may meet. No two side bars are off
place 0 together. -/
def beside (n m : Nat) (C : Fin m → Nat → Fin n → Nat → Prop) : Machine (Fin (n+m)) where
  top _ := 2
  ok i j a b := Fin.addCases (motive := fun _ => Prop)
    (fun i => Fin.addCases (motive := fun _ => Prop) (fun j => (rings n).ok i j a b) (fun _ => True) j)
    (fun t => Fin.addCases (motive := fun _ => Prop) (fun j => C t a j b) (fun _ => a = 0 ∨ b = 0) j) i

variable {n m : Nat} {C : Fin m → Nat → Fin n → Nat → Prop} {P Q : Fin (n+m) → Nat}

/-- The rings of a pose. -/
def old (P : Fin (n+m) → Nat) : Fin n → Nat := fun i => P (Fin.castAdd m i)

/-- The side bars of a pose. -/
def side (P : Fin (n+m) → Nat) : Fin m → Nat := fun t => P (Fin.natAdd n t)

/-- The pose with rings `x` and side bars `z`. -/
def put (x : Fin n → Nat) (z : Fin m → Nat) : Fin (n+m) → Nat := Fin.addCases x z

theorem old_put (x : Fin n → Nat) (z : Fin m → Nat) : old (put x z) = x :=
  funext fun i => Fin.addCases_left (motive := fun _ => Nat) i

theorem side_put (x : Fin n → Nat) (z : Fin m → Nat) : side (put x z) = z :=
  funext fun i => Fin.addCases_right (motive := fun _ => Nat) i

theorem pose_ext (a : old P = old Q) (b : side P = side Q) : P = Q := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · exact congrFun a i
  · exact congrFun b t

theorem apart_left {i j : Fin n} (ne : i ≠ j) : Fin.castAdd m i ≠ Fin.castAdd m j :=
  fun e => ne (Fin.ext (by have := congrArg Fin.val e; simpa using this))

theorem apart_right {i j : Fin m} (ne : i ≠ j) : Fin.natAdd n i ≠ Fin.natAdd n j :=
  fun e => ne (Fin.ext (by have := congrArg Fin.val e; simpa using this))

theorem apart_both (i : Fin n) (t : Fin m) : Fin.castAdd m i ≠ Fin.natAdd n t :=
  fun e => by have := congrArg Fin.val e; have := i.isLt; simp at *; omega

theorem beside_legal : (beside n m C).Legal P ↔ (rings n).Legal (old P) ∧ (∀ t, side P t ≤ 2) ∧
    (∀ t u, t ≠ u → side P t = 0 ∨ side P u = 0) ∧ ∀ t j, C t (side P t) j (old P j) := by
  constructor
  · intro l
    refine ⟨⟨fun i => l.low _,fun i j ne => ?_⟩,fun t => l.low _,fun t u ne => ?_,fun t j => ?_⟩
    · have := l.fit _ _ (apart_left (m := m) ne)
      simpa [beside, old] using this
    · have := l.fit _ _ (apart_right (n := n) ne)
      simpa [beside, side] using this
    · have := l.fit _ _ (apart_both j t).symm
      simpa [beside, old, side] using this
  · intro ⟨a,b,c,d⟩
    constructor
    · intro i
      refine Fin.addCases (fun i => ?_) (fun t => ?_) i
      · exact a.low i
      · exact b t
    · intro i j
      refine Fin.addCases (fun i => ?_) (fun t => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun u => ?_) j <;> intro ne
      · have := a.fit i j fun e => ne (by rw [e])
        simpa [beside, old] using this
      · simp [beside]
      · have := d t j
        simpa [beside, old, side] using this
      · have := c t u fun e => ne (by rw [e])
        simpa [beside, side] using this

theorem slide_split {i : Fin (n+m)} (h : Slide i P Q) :
    (side Q = side P ∧ ∃ i, Slide i (old P) (old Q)) ∨
    (old Q = old P ∧ ∃ t, Slide t (side P) (side Q)) := by
  revert h
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i <;> intro h
  · exact .inl ⟨funext fun t => h.rest _ (apart_both i t).symm,i,h.one,
      fun j ne => h.rest _ (apart_left ne)⟩
  · exact .inr ⟨funext fun i => h.rest _ (apart_both i t),t,h.one,
      fun j ne => h.rest _ (apart_right ne)⟩

theorem slide_old (a : side Q = side P) {i : Fin n} (s : Slide i (old P) (old Q)) :
    ∃ i, Slide i P Q := by
  refine ⟨Fin.castAdd m i,s.one,?_⟩
  intro j
  refine Fin.addCases (fun j => ?_) (fun t => ?_) j <;> intro ne
  · exact s.rest j fun e => ne (by rw [e])
  · exact congrFun a t

theorem slide_side (a : old Q = old P) {t : Fin m} (s : Slide t (side P) (side Q)) :
    ∃ i, Slide i P Q := by
  refine ⟨Fin.natAdd n t,s.one,?_⟩
  intro j
  refine Fin.addCases (fun j => ?_) (fun u => ?_) j <;> intro ne
  · exact congrFun a j
  · exact s.rest u fun e => ne (by rw [e])

/-- All side bars at 0. -/
def down : Fin m → Nat := fun _ => 0

theorem put_legal (c : ∀ t j b, C t 0 j b) {x : Fin n → Nat} (l : (rings n).Legal x) :
    (beside n m C).Legal (put x down) :=
  beside_legal.2 ⟨by rwa [old_put],fun t => by rw [side_put]; exact Nat.zero_le _,
    fun t u _ => .inl (by rw [side_put]; rfl),fun t j => by rw [side_put]; exact c t j _⟩

theorem put_moves (c : ∀ t j b, C t 0 j b) {x y : Fin n → Nat} {k : Nat} (h : Moves (rings n) x k y) :
    Moves (beside n m C) (put x down) k (put y down) := by
  induction h with
  | stop => exact .stop _
  | @slide p q _ _ _ lp lq s _ ih =>
    obtain ⟨i,s⟩ := slide_old (P := put p (down (m := m))) (Q := put q (down (m := m)))
      (by rw [side_put, side_put]) (by rw [old_put, old_put]; exact s)
    exact .slide (put_legal c lp) (put_legal c lq) s ih

theorem old_moves {k : Nat} (h : Moves (beside n m C) P k Q) :
    number (old Q) ≤ number (old P) + k ∧ number (old P) ≤ number (old Q) + k := by
  induction h with
  | stop => omega
  | slide lp lq s _ ih =>
    rcases slide_split s with ⟨_,s⟩ | ⟨e,_⟩
    · have := ((rings_path n).2.2.2 _ _ (beside_legal.1 lp).1 (beside_legal.1 lq).1).1 s
      omega
    · rw [e] at ih; omega

/-- Side bars that allow everything at 0 do not change distances on the track. -/
theorem put_distance (c : ∀ t j b, C t 0 j b) {x y : Fin n → Nat} (lx : (rings n).Legal x)
    (ly : (rings n).Legal y) (h : number x ≤ number y) :
    Distance (beside n m C) (put x down) (put y down) (number y - number x) := by
  refine ⟨put_moves c (rings_distance lx ly h).1,?_⟩
  intro k a
  have := old_moves a
  rw [old_put, old_put] at this
  omega

theorem number_out (n : Nat) : number (allOut n) = 0 :=
  (num_zero n).2 fun j hj => by rw [ext_lt _ hj]; rfl

theorem number_in (n : Nat) : number (lastIn n) = 2 * (2^n - 1) := by
  have l := len_pow n
  have b : number (lastIn n) = len n :=
    (num_last (rings_legal.1 lastIn_legal).low).2 fun j hj => by rw [ext_lt _ hj]; rfl
  omega

theorem put_length (c : ∀ t j b, C t 0 j b) :
    Distance (beside n m C) (put (allOut n) down) (put (lastIn n) down) (2 * (2^n - 1)) := by
  have := put_distance c (allOut_legal (n := n)) lastIn_legal (by rw [number_out]; exact Nat.zero_le _)
  rwa [number_out, number_in, Nat.sub_zero] at this

end

section

/-! ### Theorem 8 (b): a copy of the track behind every chosen pose -/

variable {n m : Nat} {C : Fin m → Nat → Fin n → Nat → Prop} {d : Fin m → Fin n → Nat}
variable {P Q A B : Fin (n+m) → Nat} {x y : Fin n → Nat} {t u : Fin m} {v w : Nat}

/-- Side bar `t` at `v`, all other side bars at 0. -/
def only (t : Fin m) (v : Nat) : Fin m → Nat := fun u => if u = t then v else 0

theorem only_at (t : Fin m) (v : Nat) : only t v t = v := if_pos rfl

theorem only_off (h : u ≠ t) : only t v u = 0 := if_neg h

theorem only_zero (t : Fin m) : only t 0 = down := by
  funext u; unfold only down; split <;> rfl

theorem only_slide (h : w = v + 1 ∨ v = w + 1) : Slide t (only t v) (only t w) :=
  ⟨by rw [only_at, only_at]; exact h,fun u ne => by rw [only_off ne, only_off ne]⟩

theorem only_inj (h : only t v = only u w) (v0 : v ≠ 0) : t = u ∧ v = w := by
  have a := congrFun h t
  rw [only_at] at a
  by_cases e : t = u
  · subst e; rw [only_at] at a; exact ⟨rfl,a⟩
  · rw [only_off e] at a; exact absurd a v0

theorem only_down (h : only t v = down) : v = 0 := by
  have a := congrFun h t
  rwa [only_at] at a

theorem put_old_side (P : Fin (n+m) → Nat) : put (old P) (side P) = P :=
  pose_ext (old_put _ _) (side_put _ _)

/-- In a legal pose at most one side bar is off place 0. -/
theorem side_cases (l : (beside n m C).Legal P) : side P = down ∨ ∃ t v, 1 ≤ v ∧ v ≤ 2 ∧ side P = only t v := by
  have h := beside_legal.1 l
  by_cases k : ∃ t, side P t ≠ 0
  · obtain ⟨t,k⟩ := k
    refine .inr ⟨t,side P t,by omega,h.2.1 t,?_⟩
    funext u
    by_cases e : u = t
    · rw [e, only_at]
    · rw [only_off e]; exact (h.2.2.1 u t e).resolve_right k
  · exact .inl (funext fun t => Classical.byContradiction fun e => k ⟨t,e⟩)

theorem only_legal (c : ∀ t j b, C t 0 j b) (l : (rings n).Legal x) (hv : v ≤ 2)
    (k : ∀ j, C t v j (x j)) : (beside n m C).Legal (put x (only t v)) := by
  refine beside_legal.2 ⟨by rwa [old_put],fun u => ?_,fun a b ne => ?_,fun u j => ?_⟩
  · rw [side_put]; unfold only; split <;> omega
  · rw [side_put]
    by_cases e : a = t
    · right; exact only_off fun f => ne (e.trans f.symm)
    · left; exact only_off e
  · rw [side_put, old_put]
    by_cases e : u = t
    · rw [e, only_at]; exact k j
    · rw [only_off e]; exact c u j _

theorem ring_step (lx : (rings n).Legal x) (ly : (rings n).Legal y) :
    (∃ i, Slide i x y) ↔ number y = number x + 1 ∨ number x = number y + 1 :=
  (rings_path n).2.2.2 x y lx ly

theorem ring_same (lx : (rings n).Legal x) (ly : (rings n).Legal y) (h : number x = number y) :
    x = y := (rings_path n).2.1 x y lx ly h

theorem step_old {v' : Fin m → Nat} (lx : (beside n m C).Legal (put x v')) (ly : (beside n m C).Legal (put y v'))
    (h : number y = number x + 1 ∨ number x = number y + 1) :
    Step (beside n m C) (put x v') (put y v') := by
  have a := (beside_legal.1 lx).1; have b := (beside_legal.1 ly).1
  rw [old_put] at a b
  refine ⟨lx,ly,slide_old (by rw [side_put, side_put]) (i := (((ring_step a b).2 h)).choose) ?_⟩
  rw [old_put, old_put]
  exact ((ring_step a b).2 h).choose_spec

theorem step_side (lx : (beside n m C).Legal (put x (only t v)))
    (ly : (beside n m C).Legal (put x (only t w))) (h : w = v + 1 ∨ v = w + 1) :
    Step (beside n m C) (put x (only t v)) (put x (only t w)) :=
  ⟨lx,ly,slide_side (by rw [old_put, old_put]) (t := t)
    (by rw [side_put, side_put]; exact only_slide h)⟩

/-- A step moves a ring by one number on the track or the side bar that is off 0. -/
theorem step_split (s : Step (beside n m C) P Q) :
    (side Q = side P ∧ (number (old Q) = number (old P) + 1 ∨ number (old P) = number (old Q) + 1)) ∨
    (old Q = old P ∧ ∃ t v w, v ≤ 2 ∧ w ≤ 2 ∧ (w = v + 1 ∨ v = w + 1) ∧ side P = only t v ∧
      side Q = only t w) := by
  obtain ⟨lp,lq,i,s⟩ := s
  have a := beside_legal.1 lp; have b := beside_legal.1 lq
  rcases slide_split s with ⟨e,s⟩ | ⟨e,t,s⟩
  · exact .inl ⟨e,(ring_step a.1 b.1).1 s⟩
  · refine .inr ⟨e,t,side P t,side Q t,a.2.1 t,b.2.1 t,s.one,?_,?_⟩
    · funext u
      by_cases k : u = t
      · rw [k, only_at]
      · rw [only_off k]
        have := s.rest u k; have := s.one
        have := a.2.2.1 u t k; have := b.2.2.1 u t k
        omega
    · funext u
      by_cases k : u = t
      · rw [k, only_at]
      · rw [only_off k]
        have := s.rest u k; have := s.one
        have := a.2.2.1 u t k; have := b.2.2.1 u t k
        omega

/-- The rings on bars 0 to n-1 and one side bar for each chosen pose `d t`. Side bar `t` may be at
place 1 only if all rings stand as in `d t`. No two side bars are off 0 together. -/
def branches (n : Nat) (d : Fin m → Fin n → Nat) : Machine (Fin (n+m)) :=
  beside n m fun t a j b => a = 1 → b = d t j

theorem branch_zero (d : Fin m → Fin n → Nat) : ∀ (t : Fin m) (j : Fin n) (b : Nat),
    (0 = 1 → b = d t j) := fun _ _ _ h => absurd h (by decide)

theorem branch_door (l : (branches n d).Legal P) (h : side P = only t 1) : old P = d t := by
  funext j
  have := (beside_legal.1 l).2.2.2 t j
  rw [h, only_at] at this
  exact this rfl

def far (a b : Nat) : Nat := (a - b) + (b - a)

open Classical in
/-- The number of moves from the pose with all bars at 0. -/
noncomputable def height (d : Fin m → Fin n → Nat) (P : Fin (n+m) → Nat) : Nat :=
  if h : ∃ t v, v ≠ 0 ∧ side P = only t v then
    (if side P h.choose = 1 then number (d h.choose) + 1
      else number (d h.choose) + 2 + far (number (old P)) (number (d h.choose)))
  else number (old P)

theorem height_down (h : side P = down) : height d P = number (old P) := by
  unfold height
  rw [dif_neg]
  intro ⟨t,v,v0,e⟩
  exact v0 (only_down (e.symm.trans h))

theorem height_only (v0 : v ≠ 0) (h : side P = only t v) : height d P =
    if v = 1 then number (d t) + 1 else number (d t) + 2 + far (number (old P)) (number (d t)) := by
  have k : ∃ t v, v ≠ 0 ∧ side P = only t v := ⟨t,v,v0,h⟩
  unfold height
  rw [dif_pos k]
  obtain ⟨w,_,e⟩ := k.choose_spec
  have := (only_inj (h.symm.trans e) v0).1
  rw [← this, h, only_at]

/-- The moves that go down. -/
theorem lower (s : Step (branches n d) P Q) :
    (height d Q = height d P + 1 ∨ height d P = height d Q + 1) ∧ (height d Q < height d P →
      (side P = down ∧ side Q = down ∧ number (old P) = number (old Q) + 1) ∨
      (∃ t, side P = only t 1 ∧ side Q = down ∧ old Q = old P) ∨
      (∃ t, side P = only t 2 ∧ side Q = only t 1 ∧ old Q = old P ∧ old P = d t) ∨
      (∃ t, side P = only t 2 ∧ side Q = only t 2 ∧
        ((number (old P) < number (d t) ∧ number (old Q) = number (old P) + 1) ∨
         (number (d t) < number (old P) ∧ number (old P) = number (old Q) + 1)))) := by
  rcases step_split s with ⟨e,near⟩ | ⟨e,t,v,w,hv,hw,one,sp,sq⟩
  · rcases side_cases s.1 with z | ⟨t,v,v1,v2,z⟩
    · rw [height_down z, height_down (e.trans z)]
      exact ⟨near,fun l => .inl ⟨z,e.trans z,by omega⟩⟩
    · by_cases k : v = 1
      · subst k
        have a := branch_door s.1 z
        have b := branch_door s.2.1 (e.trans z)
        rw [a, b] at near; omega
      · have : v = 2 := by omega
        subst this
        rw [height_only (by decide) z, height_only (by decide) (e.trans z), if_neg (by decide),
          if_neg (by decide)]
        unfold far
        exact ⟨by omega,fun l => .inr (.inr (.inr ⟨t,z,e.trans z,by omega⟩))⟩
  · have c : (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 1) := by omega
    rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have q := branch_door s.2.1 sq
      rw [only_zero] at sp
      rw [height_down sp, height_only (by decide) sq, if_pos rfl, ← e, q]
      exact ⟨by omega,fun l => by omega⟩
    · have q := branch_door s.1 sp
      rw [only_zero] at sq
      rw [height_down sq, height_only (by decide) sp, if_pos rfl, e, q]
      exact ⟨by omega,fun _ => .inr (.inl ⟨t,sp,sq,q.symm ▸ rfl⟩)⟩
    · have q := branch_door s.1 sp
      rw [height_only (by decide) sp, height_only (by decide) sq, if_pos rfl, if_neg (by decide), e, q]
      unfold far
      exact ⟨by omega,fun l => by omega⟩
    · have q := (e.symm.trans (branch_door s.2.1 sq))
      rw [height_only (by decide) sp, height_only (by decide) sq, if_pos rfl, if_neg (by decide), q]
      unfold far
      exact ⟨by omega,fun _ => .inr (.inr (.inl ⟨t,sp,sq,e.trans q,rfl⟩))⟩

theorem branches_rooted (ld : ∀ t, (rings n).Legal (d t)) : Rooted (branches n d) (height d) := by
  have zero := branch_zero d
  refine ⟨fun s => (lower s).1,?_,?_,?_⟩
  · intro p a b sa sb ha hb
    have la := (beside_legal.1 sa.2.1).1
    have lb := (beside_legal.1 sb.2.1).1
    have no : ∀ {t : Fin m} {v : Nat}, v ≠ 0 → side p = down → side p = only t v → False :=
      fun v0 x y => v0 (only_down (y.symm.trans x))
    have no2 : ∀ {t u : Fin m}, side p = only t 1 → side p = only u 2 → False := fun x y => by
      have := (only_inj (x.symm.trans y) (by decide)).2; omega
    rcases (lower sa).2 ha with ⟨z,x,g⟩ | ⟨t,z,x,g⟩ | ⟨t,z,x,g,o⟩ | ⟨t,z,x,g⟩ <;>
    rcases (lower sb).2 hb with ⟨z',x',g'⟩ | ⟨t',z',x',g'⟩ | ⟨t',z',x',g',o'⟩ | ⟨t',z',x',g'⟩
    · exact pose_ext (ring_same la lb (by omega)) (x.trans x'.symm)
    · exact (no (by decide) z z').elim
    · exact (no (by decide) z z').elim
    · exact (no (by decide) z z').elim
    · exact (no (by decide) z' z).elim
    · exact pose_ext (g.trans g'.symm) (x.trans x'.symm)
    · exact (no2 z z').elim
    · exact (no2 z z').elim
    · exact (no (by decide) z' z).elim
    · exact (no2 z' z).elim
    · have e := (only_inj (z.symm.trans z') (by decide)).1
      subst e
      exact pose_ext (g.trans g'.symm) (x.trans x'.symm)
    · have e := (only_inj (z.symm.trans z') (by decide)).1
      subst e
      rw [o] at g'; omega
    · exact (no (by decide) z' z).elim
    · exact (no2 z' z).elim
    · have e := (only_inj (z.symm.trans z') (by decide)).1
      subst e
      rw [o'] at g; omega
    · have e := (only_inj (z.symm.trans z') (by decide)).1
      subst e
      exact pose_ext (ring_same la lb (by omega)) (x.trans x'.symm)
  · intro p lp hp
    have l := (beside_legal.1 lp).1
    have top := (rings_path n).1 _ l
    have eq := put_old_side p
    suffices h : ∃ q, Step (branches n d) p q ∧ height d q + 1 ≤ height d p from h
    rcases side_cases lp with z | ⟨t,v,v1,v2,z⟩
    · rw [height_down z] at hp ⊢
      obtain ⟨x,lx,e⟩ := (rings_path n).2.2.1 (number (old p) - 1) (by omega)
      rw [z] at eq
      refine ⟨put x down,?_,?_⟩
      · have s := step_old (C := fun t a j b => a = 1 → b = d t j) (v' := down (m := m))
          (x := old p) (y := x) (by rw [eq]; exact lp) (put_legal zero lx) (by omega)
        rwa [eq] at s
      · rw [height_down (side_put _ _), old_put]; omega
    · rw [z] at eq
      by_cases k : v = 1
      · subst k
        have o := branch_door lp z
        have s := step_side (C := fun t a j b => a = 1 → b = d t j) (x := old p) (t := t) (v := 1)
          (w := 0) (by rw [eq]; exact lp) (only_legal zero l (by decide) fun j => zero t j _) (.inr rfl)
        rw [eq] at s
        refine ⟨_,s,?_⟩
        rw [height_down ((side_put _ _).trans (only_zero t)), old_put,
          height_only (by decide) z, if_pos rfl, o]
        exact Nat.le_refl _
      · have : v = 2 := by omega
        subst this
        by_cases o : old p = d t
        · have s := step_side (C := fun t a j b => a = 1 → b = d t j) (x := old p) (t := t) (v := 2)
            (w := 1) (by rw [eq]; exact lp) (only_legal zero l (by decide) fun j _ => congrFun o j)
            (.inr rfl)
          rw [eq] at s
          refine ⟨_,s,?_⟩
          rw [height_only (by decide) (side_put _ _), height_only (by decide) z, if_pos rfl,
            if_neg (by decide)]
          omega
        · have ne : number (old p) ≠ number (d t) := fun e => o (ring_same l (ld t) e)
          have top' := (rings_path n).1 _ (ld t)
          obtain ⟨x,lx,e⟩ := (rings_path n).2.2.1 (if number (old p) < number (d t) then
            number (old p) + 1 else number (old p) - 1) (by split <;> omega)
          have e' : (number (old p) < number (d t) ∧ number x = number (old p) + 1) ∨
              (number (d t) < number (old p) ∧ number (old p) = number x + 1) := by
            split at e <;> omega
          have s := step_old (C := fun t a j b => a = 1 → b = d t j) (v' := only t 2)
            (x := old p) (y := x) (by rw [eq]; exact lp)
            (only_legal zero lx (by decide) fun j h => absurd h (by decide)) (by omega)
          rw [eq] at s
          refine ⟨_,s,?_⟩
          rw [height_only (by decide) (side_put _ _), height_only (by decide) z, if_neg (by decide),
            if_neg (by decide), old_put]
          unfold far
          omega
  · intro p q lp lq hp hq
    have get : ∀ {p}, (branches n d).Legal p → height d p = 0 → side p = down ∧ number (old p) = 0 := by
      intro p lp hp
      rcases side_cases lp with z | ⟨t,v,v1,v2,z⟩
      · rw [height_down z] at hp; exact ⟨z,hp⟩
      · rw [height_only (by omega) z] at hp
        split at hp <;> omega
    have a := get lp hp; have b := get lq hq
    exact pose_ext (ring_same (beside_legal.1 lp).1 (beside_legal.1 lq).1 (a.2.trans b.2.symm))
      (a.1.trans b.1.symm)

/-- **Theorem 8 (b).** Choose `m` poses `d t` on the track of `n` rings. The machine `branches n d`
has n+m bars with three places. Its poses form a tree. From all bars at 0 to only ring n in the
shortest play has 2(2^n-1) moves. The legal poses are the track itself, one pose for each side bar
at 1, and one further copy of the track for each side bar at 2. Inside a copy the moves are those of
the rings. The only way out of copy `t` is from its pose `d t`, through the pose with side bar `t`
at 1, back to the pose `d t` of the track. -/
theorem branching (n m : Nat) (d : Fin m → Fin n → Nat) (ld : ∀ t, (rings n).Legal (d t)) :
    (∀ i, (branches n d).top i + 1 = 3) ∧ Tree (branches n d) ∧
    Distance (branches n d) (put (allOut n) down) (put (lastIn n) down) (2 * (2^n - 1)) ∧
    (∀ P, (branches n d).Legal P ↔ (∃ x, (rings n).Legal x ∧ P = put x down) ∨
      (∃ t, P = put (d t) (only t 1)) ∨ ∃ t x, (rings n).Legal x ∧ P = put x (only t 2)) ∧
    (∀ t x y, Step (branches n d) (put x (only t 2)) (put y (only t 2)) ↔ Step (rings n) x y) ∧
    (∀ t x Q, Step (branches n d) (put x (only t 2)) Q →
      (∃ y, Q = put y (only t 2)) ∨ (x = d t ∧ Q = put (d t) (only t 1))) ∧
    (∀ t Q, Step (branches n d) (put (d t) (only t 1)) Q ↔
      Q = put (d t) down ∨ Q = put (d t) (only t 2)) := by
  have zero := branch_zero d
  have two : ∀ {t : Fin m} {x : Fin n → Nat}, (rings n).Legal x →
      (branches n d).Legal (put x (only t 2)) := fun l =>
    only_legal zero l (by decide) fun j h => absurd h (by decide)
  have one : ∀ t, (branches n d).Legal (put (d t) (only t 1)) := fun t =>
    only_legal zero (ld t) (by decide) fun j _ => rfl
  refine ⟨fun _ => rfl,(branches_rooted ld).tree ⟨_,put_legal zero allOut_legal⟩,put_length zero,
    ?_,?_,?_,?_⟩
  · intro P
    constructor
    · intro l
      have a := (beside_legal.1 l).1
      have eq := put_old_side P
      rcases side_cases l with z | ⟨t,v,v1,v2,z⟩
      · rw [z] at eq; exact .inl ⟨_,a,eq.symm⟩
      · rw [z] at eq
        by_cases k : v = 1
        · subst k
          rw [branch_door l z] at eq
          exact .inr (.inl ⟨t,eq.symm⟩)
        · have : v = 2 := by omega
          subst this
          exact .inr (.inr ⟨t,_,a,eq.symm⟩)
    · rintro (⟨x,l,rfl⟩ | ⟨t,rfl⟩ | ⟨t,x,l,rfl⟩)
      · exact put_legal zero l
      · exact one t
      · exact two l
  · intro t x y
    constructor
    · intro s
      have a := (beside_legal.1 s.1).1; have b := (beside_legal.1 s.2.1).1
      rcases step_split s with ⟨_,near⟩ | ⟨_,u,v,w,_,_,o,p,q⟩
      · rw [old_put] at a b
        rw [old_put, old_put] at near
        exact ⟨a,b,(ring_step a b).2 near⟩
      · rw [side_put] at p q
        have := (only_inj p (by decide)).2; have := (only_inj q (by decide)).2
        omega
    · intro s
      exact step_old (two s.1) (two s.2.1) ((ring_step s.1 s.2.1).1 s.2.2)
  · intro t x Q s
    have eq := put_old_side Q
    rcases step_split s with ⟨e,_⟩ | ⟨e,u,v,w,_,_,o,p,q⟩
    · rw [e, side_put] at eq; exact .inl ⟨_,eq.symm⟩
    · rw [side_put] at p
      obtain ⟨rfl,rfl⟩ := only_inj p (by decide)
      have : w = 1 := by omega
      subst this
      have a := branch_door s.2.1 q
      rw [q, a] at eq
      rw [old_put] at e
      exact .inr ⟨e.symm.trans a,eq.symm⟩
  · intro t Q
    constructor
    · intro s
      have eq := put_old_side Q
      rcases step_split s with ⟨e,near⟩ | ⟨e,u,v,w,_,_,o,p,q⟩
      · rw [side_put] at e
        rw [branch_door s.2.1 e, old_put] at near; omega
      · rw [side_put] at p
        obtain ⟨rfl,rfl⟩ := only_inj p (by decide)
        rw [old_put] at e
        rw [q, e] at eq
        have : w = 0 ∨ w = 2 := by omega
        rcases this with rfl | rfl
        · rw [only_zero] at eq; exact .inl eq.symm
        · exact .inr eq.symm
    · rintro (rfl | rfl)
      · rw [← only_zero t]
        exact step_side (one t) (only_legal zero (ld t) (by decide) fun j => zero t j _) (.inr rfl)
      · exact step_side (one t) (two (ld t)) (.inl rfl)

end

section

/-! ### Theorem 8 (a): a short dead end at every second pose -/

variable {n : Nat} {P Q : Fin (n+1) → Nat} {x : Fin n → Nat}

theorem len_even : ∀ n, len n % 2 = 0
  | 0 => rfl
  | n+1 => by rw [len_succ]; have := len_even n; omega

/-- A pose of the rings has an even number exactly if no ring is half. -/
theorem even_num {f : Nat → Nat} : ∀ n, Ring n f → (LongPlays.num n f % 2 = 0 ↔ ∀ j, j < n → f j ≠ 1)
  | 0, _ => ⟨fun _ j hj => absurd hj (by omega),fun _ => rfl⟩
  | n+1, h => by
    have ih := even_num n h.down
    have e := len_even n
    have le := LongPlays.num_le f n
    have b := h.low n (by omega)
    have more : f n ≠ 1 → ((∀ j, j < n → f j ≠ 1) ↔ ∀ j, j < n+1 → f j ≠ 1) := fun k =>
      ⟨fun a j hj => by
        by_cases c : j = n
        · rw [c]; exact k
        · exact a j (by omega),fun a j hj => a j (by omega)⟩
    have c : f n = 0 ∨ f n = 1 ∨ f n = 2 := by omega
    rcases c with k | k | k
    · rw [num_out k, ih, more (by omega)]
    · rw [num_half k]
      exact ⟨fun a => by omega,fun a => absurd k (a n (by omega))⟩
    · rw [num_in k, ← more (by omega), ← ih]; omega

theorem even_number (l : (rings n).Legal x) : number x % 2 = 0 ↔ ∀ j, x j ≠ 1 := by
  refine (even_num n (rings_legal.1 l)).trans ⟨fun h j => ?_,fun h j hj => ?_⟩
  · have := h j.val j.isLt; rwa [ext_fin] at this
  · rw [ext_lt x hj]; exact h _

/-- The rings on bars 0 to n-1 and one more bar that may leave place 0 only while no ring is half. -/
def comb (n : Nat) : Machine (Fin (n+1)) := beside n 1 fun _ a _ b => a ≠ 0 → b ≠ 1

theorem comb_zero : ∀ (_ : Fin 1) (_ : Fin n) (b : Nat), (0 ≠ 0 → b ≠ 1) :=
  fun _ _ _ h => absurd rfl h

theorem comb_even (l : (comb n).Legal P) {v : Nat} (v0 : v ≠ 0) (h : side P = only 0 v) :
    number (old P) % 2 = 0 := by
  have a := beside_legal.1 l
  refine (even_number a.1).2 fun j => a.2.2.2 0 j ?_
  rw [h, only_at]; exact v0

theorem comb_legal (l : (rings n).Legal x) (e : number x % 2 = 0) {v : Nat} (hv : v ≤ 2) :
    (comb n).Legal (put x (only 0 v)) :=
  only_legal comb_zero l hv fun j _ => (even_number l).1 e j

/-- A step moves the rings with the extra bar at 0, or it moves the extra bar. -/
theorem comb_step (s : Step (comb n) P Q) :
    (side P = down ∧ side Q = down ∧
      (number (old Q) = number (old P) + 1 ∨ number (old P) = number (old Q) + 1)) ∨
    (old Q = old P ∧ ∃ v w, v ≤ 2 ∧ w ≤ 2 ∧ (w = v + 1 ∨ v = w + 1) ∧ side P = only 0 v ∧
      side Q = only 0 w) := by
  rcases step_split s with ⟨e,near⟩ | ⟨e,t,v,w,hv,hw,o,p,q⟩
  · rcases side_cases s.1 with z | ⟨t,v,v1,_,z⟩
    · exact .inl ⟨z,e.trans z,near⟩
    · have t0 : t = 0 := Fin.ext (by have := t.isLt; show t.val = 0; omega)
      subst t0
      have := comb_even s.1 (by omega) z
      have := comb_even s.2.1 (by omega) (e.trans z)
      omega
  · have t0 : t = 0 := Fin.ext (by have := t.isLt; show t.val = 0; omega)
    subst t0
    exact .inr ⟨e,v,w,hv,hw,o,p,q⟩

theorem comb_rooted (n : Nat) : Rooted (comb n) (fun P => number (old P) + side P 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p q s
    show number (old q) + side q 0 = number (old p) + side p 0 + 1 ∨
      number (old p) + side p 0 = number (old q) + side q 0 + 1
    rcases comb_step s with ⟨a,b,near⟩ | ⟨e,v,w,_,_,o,a,b⟩
    · rw [a, b]; show _ + 0 = _ + 0 + 1 ∨ _ + 0 = _ + 0 + 1; omega
    · rw [a, b, e, only_at, only_at]; omega
  · intro p a b sa sb ha hb
    have ha : number (old a) + side a 0 < number (old p) + side p 0 := ha
    have hb : number (old b) + side b 0 < number (old p) + side p 0 := hb
    have la := (beside_legal.1 sa.2.1).1
    have lb := (beside_legal.1 sb.2.1).1
    rcases comb_step sa with ⟨z,z1,g⟩ | ⟨e,v,w,_,_,o,z,z1⟩ <;>
    rcases comb_step sb with ⟨y,y1,f⟩ | ⟨e',v',w',_,_,o',y,y1⟩
    · rw [z, z1] at ha
      rw [y, y1] at hb
      have ha : _ + 0 < _ + 0 := ha
      have hb : _ + 0 < _ + 0 := hb
      exact pose_ext (ring_same la lb (by omega)) (z1.trans y1.symm)
    · have := only_down (y.symm.trans z)
      rw [y, y1, e', only_at, only_at] at hb; omega
    · have := only_down (z.symm.trans y)
      rw [z, z1, e, only_at, only_at] at ha; omega
    · rw [z, z1, e, only_at, only_at] at ha
      rw [y, y1, e', only_at, only_at] at hb
      have vv : v = v' := by
        have := congrFun (z.symm.trans y) 0
        rwa [only_at, only_at] at this
      have : w = w' := by omega
      subst this
      exact pose_ext (e.trans e'.symm) (z1.trans y1.symm)
  · intro p lp hp
    have hp : 0 < number (old p) + side p 0 := hp
    have l := (beside_legal.1 lp).1
    have top := (rings_path n).1 _ l
    have eq := put_old_side p
    suffices h : ∃ q, Step (comb n) p q ∧
      number (old q) + side q 0 < number (old p) + side p 0 from h
    rcases side_cases lp with z | ⟨t,v,v1,v2,z⟩
    · rw [z] at eq hp ⊢
      have hp : 0 < number (old p) + 0 := hp
      obtain ⟨x,lx,e⟩ := (rings_path n).2.2.1 (number (old p) - 1) (by omega)
      have s := step_old (C := fun _ a _ b => a ≠ 0 → b ≠ 1) (v' := down (m := 1))
        (x := old p) (y := x) (by rw [eq]; exact lp) (put_legal comb_zero lx) (by omega)
      rw [eq] at s
      refine ⟨_,s,?_⟩
      rw [old_put, side_put]; show _ + 0 < _ + 0; omega
    · have t0 : t = 0 := Fin.ext (by have := t.isLt; show t.val = 0; omega)
      subst t0
      have ev := comb_even lp (by omega) z
      rw [z] at eq
      have s := step_side (C := fun _ a _ b => a ≠ 0 → b ≠ 1) (x := old p) (t := 0) (v := v)
        (w := v-1) (by rw [eq]; exact lp) (comb_legal l ev (by omega)) (by omega)
      rw [eq] at s
      refine ⟨_,s,?_⟩
      rw [old_put, side_put, z, only_at, only_at]; omega
  · intro p q lp lq hp hq
    refine pose_ext (ring_same (beside_legal.1 lp).1 (beside_legal.1 lq).1 (by omega)) ?_
    funext t
    have t0 : t = 0 := Fin.ext (by have := t.isLt; show t.val = 0; omega)
    subst t0; omega

/-- **Theorem 8 (a).** Here `n` counts the rings, so the machine has n+1 bars, all with three
places. Its poses form a tree, and the shortest play from all bars at 0 to only ring n in has
2(2^n-1) moves. For every i < 2^n there is a dead end of two steps at the pose of this play that
comes after 2i moves: the extra bar goes to 1 and to 2, and from there it can only come back. Apart
from the track these are all the legal poses. So the play has 2^n dead ends. -/
theorem combing (n : Nat) :
    (∀ i, (comb n).top i + 1 = 3) ∧ Tree (comb n) ∧
    Distance (comb n) (put (allOut n) down) (put (lastIn n) down) (2 * (2^n - 1)) ∧
    (∀ i, i < 2^n → ∃ x, (rings n).Legal x ∧ number x = 2 * i ∧
      Distance (comb n) (put (allOut n) down) (put x down) (2 * i) ∧
      Distance (comb n) (put x down) (put (lastIn n) down) (2 * (2^n - 1) - 2 * i) ∧
      Step (comb n) (put x down) (put x (only 0 1)) ∧
      (∀ Q, Step (comb n) (put x (only 0 1)) Q ↔ Q = put x down ∨ Q = put x (only 0 2)) ∧
      (∀ Q, Step (comb n) (put x (only 0 2)) Q ↔ Q = put x (only 0 1))) ∧
    (∀ P, (comb n).Legal P → side P = down ∨
      (∃ i, i < 2^n ∧ number (old P) = 2 * i) ∧ (side P = only 0 1 ∨ side P = only 0 2)) := by
  refine ⟨fun _ => rfl,(comb_rooted n).tree ⟨_,put_legal comb_zero allOut_legal⟩,
    put_length comb_zero,?_,?_⟩
  · intro i hi
    obtain ⟨x,l,e⟩ := (rings_path n).2.2.1 (2*i) (by omega)
    have ev : number x % 2 = 0 := by omega
    have a := put_distance (m := 1) (C := fun _ a _ b => a ≠ 0 → b ≠ 1) comb_zero allOut_legal l (by rw [number_out]; exact Nat.zero_le _)
    have b := put_distance (m := 1) (C := fun _ a _ b => a ≠ 0 → b ≠ 1) comb_zero l lastIn_legal (by rw [number_in]; omega)
    rw [number_out, e, Nat.sub_zero] at a
    rw [number_in, e] at b
    have s01 : Step (comb n) (put x down) (put x (only 0 1)) := by
      rw [← only_zero 0]
      exact step_side (comb_legal l ev (by decide)) (comb_legal l ev (by decide)) (.inl rfl)
    have s12 : Step (comb n) (put x (only 0 1)) (put x (only 0 2)) :=
      step_side (comb_legal l ev (by decide)) (comb_legal l ev (by decide)) (.inl rfl)
    have next : ∀ v Q, v ≠ 0 → Step (comb n) (put x (only 0 v)) Q →
        ∃ w, w ≤ 2 ∧ (w = v + 1 ∨ v = w + 1) ∧ Q = put x (only 0 w) := by
      intro v Q v0 s
      have eq := put_old_side Q
      rcases comb_step s with ⟨z,_,_⟩ | ⟨g,v',w,_,hw,o,p,q⟩
      · rw [side_put] at z; exact absurd (only_down z) v0
      · rw [side_put] at p
        have := (only_inj p v0).2
        rw [old_put] at g
        rw [g, q] at eq
        exact ⟨w,hw,by omega,eq.symm⟩
    refine ⟨x,l,e,a,b,s01,fun Q => ⟨fun s => ?_,?_⟩,fun Q => ⟨fun s => ?_,?_⟩⟩
    · obtain ⟨w,_,o,k⟩ := next 1 Q (by decide) s
      have : w = 0 ∨ w = 2 := by omega
      rcases this with rfl | rfl
      · rw [only_zero] at k; exact .inl k
      · exact .inr k
    · rintro (rfl | rfl)
      · exact s01.back
      · exact s12
    · obtain ⟨w,_,o,k⟩ := next 2 Q (by decide) s
      have : w = 1 := by omega
      subst this; exact k
    · rintro rfl; exact s12.back
  · intro P l
    rcases side_cases l with z | ⟨t,v,v1,v2,z⟩
    · exact .inl z
    · have t0 : t = 0 := Fin.ext (by have := t.isLt; show t.val = 0; omega)
      subst t0
      have ev := comb_even l (by omega) z
      have top := (rings_path n).1 _ (beside_legal.1 l).1
      refine .inr ⟨⟨number (old P) / 2,by omega,by omega⟩,?_⟩
      have : v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl
      · exact .inl z
      · exact .inr z

end

end FourContacts
