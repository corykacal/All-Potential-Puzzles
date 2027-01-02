-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
/-!
How long the shortest play can be when straight bars object only in pairs.

* `two_places`: if every bar has two places, two connected poses are exactly as many moves apart
  as there are bars that stand differently, so at most n.
* `rings_path`: bars 1 to n with places 0, 1, 2, where bar i may be halfway only if bar i-1 is in
  and all bars before that are out. The legal poses are numbered 0 to 2^(n+1)-2, every number
  occurs once, and a step leads exactly from a number to a neighbouring number.
* `rings_length`: from all bars out to only the last bar in the shortest play has 2(2^n-1) moves.
* `rings_distance`, `rings_choice`: the distance of two poses is the difference of their numbers,
  and no pose has more than two moves.

`Machine`, `Legal`, `Slide`, `Steps` and `Least` are those of PairGates.lean. Bars are counted
from 0 here. See research/long_plays.md.
-/

namespace LongPlays

open PairGates

universe u

/-! ## Counting moves -/

section
variable {I : Type u} {M : Machine I} {p q r : I → Nat} {m k : Nat}

/-- A play of exactly `m` moves through legal poses. Each move shifts one bar by one place. -/
inductive Moves (M : Machine I) : (I → Nat) → Nat → (I → Nat) → Prop where
  | stop (p) : Moves M p 0 p
  | slide {p q r i m} : M.Legal p → M.Legal q → Slide i p q → Moves M q m r → Moves M p (m+1) r

/-- The shortest play from `p` to `q` has `d` moves. -/
def Distance (M : Machine I) (p q : I → Nat) (d : Nat) : Prop := Least (fun m => Moves M p m q) d

theorem steps_moves : Steps M p q ↔ ∃ m, Moves M p m q := by
  constructor
  · intro h
    induction h with
    | stop => exact ⟨0,.stop _⟩
    | slide lp lq s _ ih => obtain ⟨m,h⟩ := ih; exact ⟨m+1,.slide lp lq s h⟩
  · intro h
    obtain ⟨m,h⟩ := h
    induction h with
    | stop => exact .stop _
    | slide lp lq s _ ih => exact .slide lp lq s ih

theorem Moves.join (a : Moves M p m q) (b : Moves M q k r) : Moves M p (m+k) r := by
  induction a with
  | stop => simpa using b
  | slide lp lq s _ ih =>
    have := Moves.slide lp lq s (ih b)
    rwa [Nat.add_right_comm] at this

theorem Moves.back (a : Moves M p m q) : Moves M q m p := by
  induction a with
  | stop => exact .stop _
  | slide lp lq s _ ih => exact ih.join (.slide lq lp s.back (.stop _))

end

/-! ## Two places -/

section
variable {n : Nat} {M : Machine (Fin n)} {p q r s : Fin n → Nat}

/-- The places of the bars as a list that continues with zeros. -/
def ext (p : Fin n → Nat) (j : Nat) : Nat := if h : j < n then p ⟨j,h⟩ else 0

theorem ext_fin (p : Fin n → Nat) (i : Fin n) : ext p i.val = p i := dif_pos i.isLt

theorem ext_lt (p : Fin n → Nat) {j : Nat} (h : j < n) : ext p j = p ⟨j,h⟩ := dif_pos h

/-- The number of bars that stand differently. -/
def gap : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n+1, f, g => gap n f g + if f n = g n then 0 else 1

theorem gap_le (f g : Nat → Nat) : ∀ n, gap n f g ≤ n
  | 0 => Nat.le_refl 0
  | n+1 => by
    have := gap_le f g n
    unfold gap
    split <;> omega

theorem gap_same {f g h : Nat → Nat} : ∀ n, (∀ j, j < n → f j = h j) → gap n f g = gap n h g
  | 0, _ => rfl
  | n+1, e => by
    unfold gap
    rw [gap_same n fun j hj => e j (by omega), e n (by omega)]

theorem gap_self (f : Nat → Nat) : ∀ n, gap n f f = 0
  | 0 => rfl
  | n+1 => by unfold gap; rw [gap_self f n, if_pos rfl]

theorem gap_zero {f g : Nat → Nat} : ∀ n, gap n f g = 0 → ∀ j, j < n → f j = g j
  | 0, _, j, hj => absurd hj (by omega)
  | n+1, h, j, hj => by
    unfold gap at h
    by_cases e : f n = g n
    · by_cases k : j = n
      · rw [k]; exact e
      · exact gap_zero n (by omega) j (by omega)
    · rw [if_neg e] at h; omega

theorem gap_step {f g h : Nat → Nat} {i : Nat} : ∀ n, (∀ j, j < n → j ≠ i → h j = f j) →
    gap n f g ≤ gap n h g + 1
  | 0, _ => Nat.zero_le _
  | n+1, e => by
    by_cases k : n = i
    · have : gap n f g = gap n h g := gap_same n fun j hj => (e j (by omega) (by omega)).symm
      unfold gap
      rw [this]
      split <;> split <;> omega
    · have := gap_step (g := g) n fun j hj ne => e j (by omega) ne
      unfold gap
      rw [e n (by omega) k]
      omega

theorem gap_drop {f g h : Nat → Nat} {i : Nat} : ∀ n, i < n → (∀ j, j < n → j ≠ i → h j = f j) →
    f i ≠ g i → h i = g i → gap n f g = gap n h g + 1
  | 0, hi, _, _, _ => absurd hi (by omega)
  | n+1, hi, e, ne, eq => by
    by_cases k : n = i
    · have : gap n f g = gap n h g := gap_same n fun j hj => (e j (by omega) (by omega)).symm
      subst k
      unfold gap
      rw [this, if_neg ne, if_pos eq]
    · have := gap_drop (g := g) n (by omega) (fun j hj ne => e j (by omega) ne) ne eq
      unfold gap
      rw [e n (by omega) k]
      omega

/-- The majority of three places of a bar with two places. -/
def maj (p r q : Fin n → Nat) : Fin n → Nat := fun i => if p i = q i then p i else r i

theorem maj_legal (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lr : M.Legal r) (lq : M.Legal q) :
    M.Legal (maj p r q) := by
  constructor
  · intro i
    show (if p i = q i then p i else r i) ≤ M.top i
    split
    · exact lp.low i
    · exact lr.low i
  · intro i j ne
    have hi := two i; have hj := two j
    have pi := lp.low i; have pj := lp.low j; have ri := lr.low i; have rj := lr.low j
    have qi := lq.low i; have qj := lq.low j
    have a := lp.fit i j ne; have b := lr.fit i j ne; have c := lq.fit i j ne
    show M.ok i j (if p i = q i then p i else r i) (if p j = q j then p j else r j)
    by_cases x : p i = q i <;> by_cases y : p j = q j
    · rw [if_pos x, if_pos y]; exact a
    · rw [if_pos x, if_neg y]
      by_cases z : r j = p j
      · rw [z]; exact a
      · have : r j = q j := by omega
        rw [this, x]; exact c
    · rw [if_neg x, if_pos y]
      by_cases z : r i = p i
      · rw [z]; exact a
      · have : r i = q i := by omega
        rw [this, y]; exact c
    · rw [if_neg x, if_neg y]; exact b

/-- As long as the goal is not reached, some legal move brings a bar to its goal for good. -/
theorem helpful (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lq : M.Legal q) (h : Steps M r q) :
    M.Legal r → maj p r q = p → p = q ∨
      ∃ i t, M.Legal t ∧ Slide i p t ∧ p i ≠ q i ∧ t i = q i := by
  induction h with
  | stop r =>
    intro _ e
    left
    funext i
    have := congrFun e i
    unfold maj at this
    by_cases k : p i = r i
    · exact k
    · rw [if_neg k] at this; exact this.symm
  | @slide r t q i _ lt s _ ih =>
    intro _ e
    by_cases same : maj p t q = p
    · exact ih lq lt same
    · right
      have off : ∀ j, j ≠ i → maj p t q j = p j := by
        intro j ne
        have := congrFun e j
        unfold maj at this ⊢
        rw [s.rest j ne]; exact this
      have at_i : maj p t q i ≠ p i := by
        intro k
        apply same
        funext j
        by_cases ne : j = i
        · rw [ne]; exact k
        · exact off j ne
      have diff : p i ≠ q i := by
        intro k; apply at_i; unfold maj; rw [if_pos k]
      have val : maj p t q i = t i := by unfold maj; rw [if_neg diff]
      have hi := two i; have a := lp.low i; have b := lq.low i; have c := lt.low i
      rw [val] at at_i
      refine ⟨i,maj p t q,maj_legal two lp lt lq,⟨?_,off⟩,diff,?_⟩
      · rw [val]; omega
      · rw [val]; omega

theorem Steps.move_back (h : Steps M p q) {t : Fin n → Nat} {i : Fin n} (lp : M.Legal p)
    (lt : M.Legal t) (s : Slide i p t) : Steps M t q := .slide lt lp s.back h

theorem moves_gap (a : Moves M p m q) : gap n (ext p) (ext q) ≤ m := by
  induction a with
  | stop p => rw [gap_self]; exact Nat.le_refl 0
  | @slide p t q i m _ _ s _ ih =>
    have := gap_step (f := ext p) (g := ext q) (h := ext t) (i := i.val) n (by
      intro j hj ne
      rw [ext_lt _ hj, ext_lt _ hj]
      exact s.rest ⟨j,hj⟩ fun e => ne (congrArg Fin.val e))
    omega

theorem two_places_play (two : ∀ i, M.top i ≤ 1) (lq : M.Legal q) : ∀ d p, M.Legal p →
    Steps M p q → gap n (ext p) (ext q) = d → Moves M p d q
  | 0, p, _, _, e => by
    have : p = q := by
      funext i
      have := gap_zero n e i.val i.isLt
      rwa [ext_fin, ext_fin] at this
    rw [this]; exact .stop q
  | d+1, p, lp, h, e => by
    have start : maj p p q = p := by funext i; unfold maj; split <;> rfl
    cases helpful two lp lq h lp start with
    | inl same => rw [same, gap_self] at e; exact absurd e (by omega)
    | inr k =>
      obtain ⟨i,t,lt,s,ne,eq⟩ := k
      have drop := gap_drop (f := ext p) (g := ext q) (h := ext t) n i.isLt (by
        intro j hj ne
        rw [ext_lt _ hj, ext_lt _ hj]
        exact s.rest ⟨j,hj⟩ fun e => ne (congrArg Fin.val e))
        (by rw [ext_fin, ext_fin]; exact ne) (by rw [ext_fin, ext_fin]; exact eq)
      exact .slide lp lt s (two_places_play two lq d t lt (Steps.move_back h lp lt s) (by omega))

/-- **Two places.** If every bar has at most two places, connected poses are exactly as many moves
apart as there are bars that stand differently. That is at most the number of bars. -/
theorem two_places (M : Machine (Fin n)) (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p)
    (lq : M.Legal q) (h : Steps M p q) :
    Distance M p q (gap n (ext p) (ext q)) ∧ gap n (ext p) (ext q) ≤ n :=
  ⟨⟨two_places_play two lq _ p lp h rfl,fun _ a => moves_gap a⟩,gap_le _ _ n⟩

end

/-! ## The rings -/

section

/-- The number of the last pose: 0, 2, 6, 14, 30, ... -/
def len : Nat → Nat
  | 0 => 0
  | n+1 => 2 * len n + 2

theorem len_succ (n : Nat) : len (n+1) = 2 * len n + 2 := rfl

theorem len_pow : ∀ n, len n + 2 = 2 * 2^n
  | 0 => rfl
  | n+1 => by
    have := len_pow n
    have e : 2^(n+1) = 2^n * 2 := Nat.pow_succ 2 n
    rw [len_succ]
    omega

/-- The rule of the rings for the first `n` bars. -/
structure Ring (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ i, i < n → f i ≤ 2
  guard : ∀ i, i < n → f i = 1 → (∀ j, j + 1 = i → f j = 2) ∧ ∀ j, j + 2 ≤ i → f j = 0

/-- Among the first `n` bars only the last one is in. -/
def Only (n : Nat) (f : Nat → Nat) : Prop := ∀ j, j < n → f j = if j + 1 = n then 2 else 0

/-- The number of a pose on the single track. -/
def num : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => if f n = 0 then num n f else if f n = 1 then len n + 1 else 2 * len n + 2 - num n f

variable {n : Nat} {f g : Nat → Nat}

theorem num_out (h : f n = 0) : num (n+1) f = num n f := if_pos h

theorem num_half (h : f n = 1) : num (n+1) f = len n + 1 := by
  unfold num; rw [if_neg (by omega), if_pos h]

theorem num_in (h : f n = 2) : num (n+1) f = 2 * len n + 2 - num n f := by
  rw [num, if_neg (by omega), if_neg (by omega)]

theorem num_le (f : Nat → Nat) : ∀ n, num n f ≤ len n
  | 0 => Nat.le_refl 0
  | n+1 => by
    have := num_le f n
    rw [len_succ, num]
    split
    · omega
    · split <;> omega

theorem num_same : ∀ n, (∀ j, j < n → f j = g j) → num n f = num n g
  | 0, _ => rfl
  | n+1, e => by
    unfold num
    rw [num_same n fun j hj => e j (by omega), e n (by omega)]

theorem Ring.down (h : Ring (n+1) f) : Ring n f :=
  ⟨fun i hi => h.low i (by omega),fun i hi => h.guard i (by omega)⟩

theorem Ring.last (h : Ring (n+1) f) (half : f n = 1) : Only n f := by
  intro j hj
  have g := h.guard n (by omega) half
  split
  · exact g.1 j (by assumption)
  · exact g.2 j (by omega)

theorem Only.same (a : Only n f) (b : Only n g) : ∀ j, j < n → f j = g j :=
  fun j hj => (a j hj).trans (b j hj).symm

theorem num_zero : ∀ n, num n f = 0 ↔ ∀ j, j < n → f j = 0
  | 0 => ⟨fun _ j hj => absurd hj (by omega),fun _ => rfl⟩
  | n+1 => by
    have ih := num_zero n
    have le := num_le f n
    constructor
    · intro h
      by_cases z : f n = 0
      · rw [num_out z] at h
        intro j hj
        by_cases k : j = n
        · rw [k]; exact z
        · exact ih.1 h j (by omega)
      · by_cases o : f n = 1
        · rw [num_half o] at h; omega
        · rw [num, if_neg z, if_neg o] at h; omega
    · intro h
      rw [num_out (h n (by omega))]
      exact ih.2 fun j hj => h j (by omega)

theorem num_last (low : ∀ i, i < n → f i ≤ 2) : num n f = len n ↔ Only n f := by
  cases n with
  | zero => exact ⟨fun _ j hj => absurd hj (by omega),fun _ => rfl⟩
  | succ n =>
    have le := num_le f n
    have z := num_zero (f := f) n
    have b := low n (by omega)
    constructor
    · intro h
      have k : f n = 2 := by
        apply Classical.byContradiction
        intro k
        by_cases o : f n = 0
        · rw [num_out o, len_succ] at h; omega
        · rw [num_half (by omega), len_succ] at h; omega
      rw [num_in k, len_succ] at h
      intro j hj
      by_cases e : j = n
      · rw [e, if_pos rfl]; exact k
      · rw [if_neg (by omega)]; exact z.1 (by omega) j (by omega)
    · intro h
      have k : f n = 2 := by rw [h n (by omega), if_pos rfl]
      have : num n f = 0 := z.2 fun j hj => by rw [h j (by omega), if_neg (by omega)]
      rw [num_in k, this]
      rfl

theorem num_inj : ∀ n, Ring n f → Ring n g → num n f = num n g → ∀ j, j < n → f j = g j
  | 0, _, _, _, j, hj => absurd hj (by omega)
  | n+1, a, b, e, j, hj => by
    have af := a.low n (by omega); have bg := b.low n (by omega)
    have lf := num_le f n; have lg := num_le g n
    have fin : f n = g n → (∀ j, j < n → f j = g j) → f j = g j := by
      intro x y
      by_cases k : j = n
      · rw [k]; exact x
      · exact y j (by omega)
    have cf : f n = 0 ∨ f n = 1 ∨ f n = 2 := by omega
    have cg : g n = 0 ∨ g n = 1 ∨ g n = 2 := by omega
    rcases cf with x | x | x <;> rcases cg with y | y | y
    · rw [num_out x, num_out y] at e
      exact fin (by omega) (num_inj n a.down b.down e)
    · rw [num_out x, num_half y] at e; omega
    · rw [num_out x, num_in y] at e; omega
    · rw [num_half x, num_out y] at e; omega
    · exact fin (by omega) ((a.last x).same (b.last y))
    · rw [num_half x, num_in y] at e; omega
    · rw [num_in x, num_out y] at e; omega
    · rw [num_in x, num_half y] at e; omega
    · rw [num_in x, num_in y] at e
      exact fin (by omega) (num_inj n a.down b.down (by omega))

/-- One bar among the first `n` moves by one place. -/
def Near (n : Nat) (f g : Nat → Nat) : Prop :=
  ∃ i, i < n ∧ (g i = f i + 1 ∨ f i = g i + 1) ∧ ∀ j, j < n → j ≠ i → g j = f j

theorem near_num : ∀ n, Ring n f → Ring n g → Near n f g →
    num n g = num n f + 1 ∨ num n f = num n g + 1
  | 0, _, _, h => by obtain ⟨i,hi,_⟩ := h; exact absurd hi (by omega)
  | n+1, a, b, h => by
    obtain ⟨i,hi,one,rest⟩ := h
    have af := a.low n (by omega); have bg := b.low n (by omega)
    have lf := num_le f n; have lg := num_le g n
    by_cases k : i = n
    · subst k
      have same : ∀ j, j < i → g j = f j := fun j hj => rest j (by omega) (by omega)
      have e : num i g = num i f := num_same i same
      have top : f i = 1 ∨ g i = 1 → num i f = len i := by
        intro h
        rcases h with h | h
        · exact (num_last a.down.low).2 (a.last h)
        · rw [← e]; exact (num_last b.down.low).2 (b.last h)
      have cf : f i = 0 ∨ f i = 1 ∨ f i = 2 := by omega
      rcases cf with x | x | x
      · have y : g i = 1 := by omega
        rw [num_out x, num_half y]; have := top (.inr y); omega
      · have t := top (.inl x)
        by_cases y : g i = 0
        · rw [num_half x, num_out y]; omega
        · rw [num_half x, num_in (by omega : g i = 2)]; omega
      · have y : g i = 1 := by omega
        rw [num_in x, num_half y]; have := top (.inr y); omega
    · have eq : g n = f n := rest n (by omega) (by omega)
      have near : Near n f g := ⟨i,by omega,one,fun j hj ne => rest j (by omega) ne⟩
      have ih := near_num n a.down b.down near
      have cf : f n = 0 ∨ f n = 1 ∨ f n = 2 := by omega
      rcases cf with x | x | x
      · rw [num_out x, num_out (eq.trans x)]; exact ih
      · have := (a.last x).same (b.last (eq.trans x)) i (by omega)
        omega
      · rw [num_in x, num_in (eq.trans x)]; omega

theorem num_near : ∀ n, Ring n f → Ring n g →
    (num n g = num n f + 1 ∨ num n f = num n g + 1) → Near n f g
  | 0, _, _, h => by
    have : num 0 f = 0 := rfl
    have : num 0 g = 0 := rfl
    omega
  | n+1, a, b, h => by
    have af := a.low n (by omega); have bg := b.low n (by omega)
    have lf := num_le f n; have lg := num_le g n
    have up : f n = g n → Near n f g → Near (n+1) f g := by
      intro e k
      obtain ⟨i,hi,one,rest⟩ := k
      refine ⟨i,by omega,one,fun j hj ne => ?_⟩
      by_cases k : j = n
      · rw [k]; exact e.symm
      · exact rest j (by omega) ne
    have turn : (g n = f n + 1 ∨ f n = g n + 1) → Only n f → Only n g → Near (n+1) f g := by
      intro one x y
      exact ⟨n,by omega,one,fun j hj ne => y.same x j (by omega)⟩
    have cf : f n = 0 ∨ f n = 1 ∨ f n = 2 := by omega
    have cg : g n = 0 ∨ g n = 1 ∨ g n = 2 := by omega
    rcases cf with x | x | x <;> rcases cg with y | y | y
    · rw [num_out x, num_out y] at h
      exact up (by omega) (num_near n a.down b.down h)
    · rw [num_out x, num_half y] at h
      exact turn (by omega) ((num_last a.down.low).1 (by omega)) (b.last y)
    · rw [num_out x, num_in y] at h; omega
    · rw [num_half x, num_out y] at h
      exact turn (by omega) (a.last x) ((num_last b.down.low).1 (by omega))
    · rw [num_half x, num_half y] at h; omega
    · rw [num_half x, num_in y] at h
      exact turn (by omega) (a.last x) ((num_last b.down.low).1 (by omega))
    · rw [num_in x, num_out y] at h; omega
    · rw [num_in x, num_half y] at h
      exact turn (by omega) ((num_last a.down.low).1 (by omega)) (b.last y)
    · rw [num_in x, num_in y] at h
      exact up (by omega) (num_near n a.down b.down (by omega))

def set (f : Nat → Nat) (n a : Nat) : Nat → Nat := fun j => if j = n then a else f j

theorem ring_set (h : Ring n f) {a : Nat} (ok : a = 0 ∨ a = 2 ∨ (a = 1 ∧ Only n f)) :
    Ring (n+1) (set f n a) := by
  have at_n : set f n a n = a := if_pos rfl
  have off : ∀ j, j < n → set f n a j = f j := fun j hj => if_neg (by omega)
  constructor
  · intro i hi
    by_cases k : i = n
    · rw [k, at_n]; omega
    · rw [off i (by omega)]; exact h.low i (by omega)
  · intro i hi half
    by_cases k : i = n
    · subst k
      rw [at_n] at half
      have o : Only i f := by
        rcases ok with k | k | k
        · omega
        · omega
        · exact k.2
      constructor
      · intro j hj; rw [off j (by omega), o j (by omega), if_pos hj]
      · intro j hj; rw [off j (by omega), o j (by omega), if_neg (by omega)]
    · rw [off i (by omega)] at half
      have g := h.guard i (by omega) half
      constructor
      · intro j hj; rw [off j (by omega)]; exact g.1 j hj
      · intro j hj; rw [off j (by omega)]; exact g.2 j hj

theorem num_onto : ∀ n r, r ≤ len n → ∃ f, Ring n f ∧ num n f = r
  | 0, r, h => ⟨fun _ => 0,⟨fun _ _ => by omega,fun _ hi => absurd hi (by omega)⟩,by
      have : len 0 = 0 := rfl
      have : num 0 (fun _ => 0) = 0 := rfl
      omega⟩
  | n+1, r, h => by
    have l : len (n+1) = 2 * len n + 2 := rfl
    have off : ∀ (f : Nat → Nat) a, num n (set f n a) = num n f := fun f a =>
      num_same n fun j hj => if_neg (by omega)
    have at_n : ∀ (f : Nat → Nat) a, set f n a n = a := fun f a => if_pos rfl
    by_cases low : r ≤ len n
    · obtain ⟨f,a,e⟩ := num_onto n r low
      exact ⟨set f n 0,ring_set a (.inl rfl),by rw [num_out (at_n f 0), off, e]⟩
    · by_cases mid : r = len n + 1
      · obtain ⟨f,a,e⟩ := num_onto n (len n) (Nat.le_refl _)
        refine ⟨set f n 1,ring_set a (.inr (.inr ⟨rfl,(num_last a.low).1 e⟩)),?_⟩
        rw [num_half (at_n f 1), mid]
      · obtain ⟨f,a,e⟩ := num_onto n (2 * len n + 2 - r) (by omega)
        exact ⟨set f n 2,ring_set a (.inr (.inl rfl)),by rw [num_in (at_n f 2), off, e]; omega⟩

end

section
variable {n : Nat} {p q : Fin n → Nat}

/-- Bars 0 to n-1 with the places 0 (out), 1 (halfway) and 2 (in). Bar `i` may be halfway only if
the bar before it is in and all earlier bars are out. Every condition concerns two bars. -/
def rings (n : Nat) : Machine (Fin n) where
  top _ := 2
  ok i j a b := a = 1 → (j.val + 1 = i.val → b = 2) ∧ (j.val + 2 ≤ i.val → b = 0)

theorem rings_legal : (rings n).Legal p ↔ Ring n (ext p) := by
  constructor
  · intro h
    constructor
    · intro i hi; rw [ext_lt p hi]; exact h.low ⟨i,hi⟩
    · intro i hi half
      rw [ext_lt p hi] at half
      constructor
      · intro j hj
        rw [ext_lt p (by omega : j < n)]
        exact (h.fit ⟨i,hi⟩ ⟨j,by omega⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
          half).1 hj
      · intro j hj
        rw [ext_lt p (by omega : j < n)]
        exact (h.fit ⟨i,hi⟩ ⟨j,by omega⟩ (fun e => by have := congrArg Fin.val e; simp at this; omega)
          half).2 hj
  · intro h
    constructor
    · intro i; have := h.low i.val i.isLt; rw [ext_fin] at this; exact this
    · intro i j _ half
      have g := h.guard i.val i.isLt (by rw [ext_fin]; exact half)
      constructor
      · intro k; have := g.1 j.val k; rwa [ext_fin] at this
      · intro k; have := g.2 j.val k; rwa [ext_fin] at this

theorem slide_near : (∃ i, Slide i p q) ↔ Near n (ext p) (ext q) := by
  constructor
  · intro h
    obtain ⟨i,s⟩ := h
    refine ⟨i.val,i.isLt,?_,?_⟩
    · rw [ext_fin, ext_fin]; exact s.one
    · intro j hj ne
      rw [ext_lt p hj, ext_lt q hj]
      exact s.rest ⟨j,hj⟩ fun e => ne (congrArg Fin.val e)
  · intro h
    obtain ⟨i,hi,one,rest⟩ := h
    refine ⟨⟨i,hi⟩,?_,?_⟩
    · rw [ext_lt p hi, ext_lt q hi] at one; exact one
    · intro j ne
      have := rest j.val j.isLt fun e => ne (Fin.ext e)
      rwa [ext_fin, ext_fin] at this

/-- The number of a pose on the track of the rings. -/
def number (p : Fin n → Nat) : Nat := num n (ext p)

/-- **The rings have a single track.** The numbers of the legal poses are 0 to 2^(n+1)-2, each
exactly once, and one step leads exactly to the neighbouring numbers. -/
theorem rings_path (n : Nat) :
    (∀ p, (rings n).Legal p → number p < 2^(n+1) - 1) ∧
    (∀ p q, (rings n).Legal p → (rings n).Legal q → number p = number q → p = q) ∧
    (∀ r, r < 2^(n+1) - 1 → ∃ p, (rings n).Legal p ∧ number p = r) ∧
    (∀ p q, (rings n).Legal p → (rings n).Legal q →
      ((∃ i, Slide i p q) ↔ number q = number p + 1 ∨ number p = number q + 1)) := by
  have l := len_pow n
  have e : 2^(n+1) = 2^n * 2 := Nat.pow_succ 2 n
  refine ⟨?_,?_,?_,?_⟩
  · intro p _
    have := num_le (ext p) n
    unfold number
    omega
  · intro p q lp lq h
    funext i
    have := num_inj n (rings_legal.1 lp) (rings_legal.1 lq) h i.val i.isLt
    rwa [ext_fin, ext_fin] at this
  · intro r hr
    obtain ⟨f,a,h⟩ := num_onto n r (by omega)
    have same : ∀ j, j < n → ext (fun i : Fin n => f i.val) j = f j := fun j hj => ext_lt _ hj
    refine ⟨fun i => f i.val,rings_legal.2 ?_,(num_same n same).trans h⟩
    constructor
    · intro i hi; rw [same i hi]; exact a.low i hi
    · intro i hi half
      rw [same i hi] at half
      have g := a.guard i hi half
      constructor
      · intro j hj; rw [same j (by omega)]; exact g.1 j hj
      · intro j hj; rw [same j (by omega)]; exact g.2 j hj
  · intro p q lp lq
    rw [slide_near]
    exact ⟨near_num n (rings_legal.1 lp) (rings_legal.1 lq),
      num_near n (rings_legal.1 lp) (rings_legal.1 lq)⟩

theorem number_moves {m : Nat} (h : Moves (rings n) p m q) :
    number q ≤ number p + m ∧ number p ≤ number q + m := by
  induction h with
  | stop => omega
  | slide lp lq s _ ih =>
    have := ((rings_path n).2.2.2 _ _ lp lq).1 ⟨_,s⟩
    omega

theorem number_play (lq : (rings n).Legal q) : ∀ m p, (rings n).Legal p →
    number q = number p + m → Moves (rings n) p m q
  | 0, p, lp, e => by
    have : p = q := (rings_path n).2.1 p q lp lq e.symm
    rw [this]; exact .stop q
  | m+1, p, lp, e => by
    have top := (rings_path n).1 q lq
    obtain ⟨t,lt,h⟩ := (rings_path n).2.2.1 (number p + 1) (by omega)
    obtain ⟨i,s⟩ := ((rings_path n).2.2.2 p t lp lt).2 (.inl h)
    exact .slide lp lt s (number_play lq m t lt (by omega))

/-- The distance of two poses of the rings is the difference of their numbers. -/
theorem rings_distance (lp : (rings n).Legal p) (lq : (rings n).Legal q)
    (h : number p ≤ number q) : Distance (rings n) p q (number q - number p) := by
  refine ⟨number_play lq _ p lp (by omega),?_⟩
  intro k a
  have := number_moves a
  omega

/-- All bars out. -/
def allOut (n : Nat) : Fin n → Nat := fun _ => 0

/-- Only the last bar in. -/
def lastIn (n : Nat) : Fin n → Nat := fun i => if i.val + 1 = n then 2 else 0

theorem allOut_legal : (rings n).Legal (allOut n) := by
  constructor
  · intro i; exact Nat.zero_le _
  · intro i j _ h; exact absurd h (by unfold allOut; omega)

theorem lastIn_legal : (rings n).Legal (lastIn n) := by
  constructor
  · intro i
    show (if i.val + 1 = n then 2 else 0) ≤ 2
    split <;> omega
  · intro i j _ h
    have : (if i.val + 1 = n then 2 else 0) = 1 := h
    split at this <;> omega

/-- **Exact length.** The shortest play from all bars out to only the last bar in has
2(2^n-1) moves. -/
theorem rings_length (n : Nat) : Distance (rings n) (allOut n) (lastIn n) (2 * (2^n - 1)) := by
  have l := len_pow n
  have a : number (allOut n) = 0 := (num_zero n).2 fun j hj => by rw [ext_lt _ hj]; rfl
  have b : number (lastIn n) = len n :=
    (num_last (rings_legal.1 lastIn_legal).low).2 fun j hj => by rw [ext_lt _ hj]; rfl
  have := rings_distance allOut_legal (lastIn_legal (n := n)) (by omega)
  have e : number (lastIn n) - number (allOut n) = 2 * (2^n - 1) := by omega
  rwa [e] at this

/-- At most two moves are possible at any pose, one in each direction along the track. -/
theorem rings_choice {a b c : Fin n → Nat} (lp : (rings n).Legal p) (la : (rings n).Legal a)
    (lb : (rings n).Legal b) (lc : (rings n).Legal c) (pa : ∃ i, Slide i p a)
    (pb : ∃ i, Slide i p b) (pc : ∃ i, Slide i p c) : a = b ∨ a = c ∨ b = c := by
  have h := rings_path n
  have x := (h.2.2.2 p a lp la).1 pa
  have y := (h.2.2.2 p b lp lb).1 pb
  have z := (h.2.2.2 p c lp lc).1 pc
  by_cases ab : number a = number b
  · exact .inl (h.2.1 a b la lb ab)
  · by_cases ac : number a = number c
    · exact .inr (.inl (h.2.1 a c la lc ac))
    · exact .inr (.inr (h.2.1 b c lb lc (by omega)))

end

end LongPlays
