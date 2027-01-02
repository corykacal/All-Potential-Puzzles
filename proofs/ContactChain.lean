import LongPlays
/-!
A chain of bars in which every bar touches only its two neighbours and the shortest play is
exponentially long.

* `chain_path`: bars 1 to n with places 0 to 4, where a bar at place 0 or 4 needs the bar before
  it at 0 and a bar at place 2 needs it at 4. The legal poses are numbered 0 to 4(2^n-1), every
  number occurs once, and a step leads exactly from a number to a neighbouring number.
* `chain_length`: from all bars at 0 to only the last bar at 4 the shortest play has 4(2^n-1)
  moves.

Needs PairGates.lean and LongPlays.lean. Bars are counted from 0 here. See research/long_plays.md.
-/

namespace LongPlays

open PairGates

/-! ## A chain in which every bar touches only its neighbours -/

section

/-- The number of the last pose of the chain: 0, 4, 12, 28, 60, ... -/
def far : Nat → Nat
  | 0 => 0
  | n+1 => 2 * far n + 4

theorem far_pow : ∀ n, far n + 4 = 4 * 2^n
  | 0 => rfl
  | n+1 => by
    have := far_pow n
    have e : 2^(n+1) = 2^n * 2 := Nat.pow_succ 2 n
    have : far (n+1) = 2 * far n + 4 := rfl
    omega

/-- The rule of the chain for the first `n` bars. -/
structure Link (n : Nat) (f : Nat → Nat) : Prop where
  low : ∀ i, i < n → f i ≤ 4
  tie : ∀ i, i + 1 < n → (f (i+1) = 0 ∨ f (i+1) = 4 → f i = 0) ∧ (f (i+1) = 2 → f i = 4)

def Zero (n : Nat) (f : Nat → Nat) : Prop := ∀ j, j < n → f j = 0

def Top (n : Nat) (f : Nat → Nat) : Prop := ∀ j, j < n → f j = if j + 1 = n then 4 else 0

/-- The number of a pose of the chain on its single track. -/
def count : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => if f n = 0 then 0 else if f n = 1 then count n f + 1 else if f n = 2 then far n + 2
      else if f n = 3 then 2 * far n + 3 - count n f else 2 * far n + 4

variable {n : Nat} {f g : Nat → Nat}

theorem count_cases (h : f n ≤ 4) :
    (f n = 0 ∧ count (n+1) f = 0) ∨ (f n = 1 ∧ count (n+1) f = count n f + 1) ∨
    (f n = 2 ∧ count (n+1) f = far n + 2) ∨ (f n = 3 ∧ count (n+1) f = 2 * far n + 3 - count n f) ∨
    (f n = 4 ∧ count (n+1) f = 2 * far n + 4) := by
  have c : f n = 0 ∨ f n = 1 ∨ f n = 2 ∨ f n = 3 ∨ f n = 4 := by omega
  rcases c with e | e | e | e | e <;> simp [count, e]

theorem count_le : ∀ n, Link n f → count n f ≤ far n
  | 0, _ => Nat.le_refl 0
  | n+1, h => by
    have ih := count_le n ⟨fun i hi => h.low i (by omega),fun i hi => h.tie i (by omega)⟩
    have l : far (n+1) = 2 * far n + 4 := rfl
    rcases count_cases (h.low n (by omega)) with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩ <;> omega

theorem count_same : ∀ n, (∀ j, j < n → f j = g j) → count n f = count n g
  | 0, _ => rfl
  | n+1, e => by
    unfold count
    rw [count_same n fun j hj => e j (by omega), e n (by omega)]

theorem Link.down (h : Link (n+1) f) : Link n f :=
  ⟨fun i hi => h.low i (by omega),fun i hi => h.tie i (by omega)⟩

theorem zero_below : ∀ n, Link (n+1) f → (f n = 0 ∨ f n = 4) → Zero n f
  | 0, _, _ => fun j hj => absurd hj (by omega)
  | n+1, h, e => by
    have z := (h.tie n (by omega)).1 e
    intro j hj
    by_cases k : j = n
    · rw [k]; exact z
    · exact zero_below n h.down (.inl z) j (by omega)

theorem top_below (h : Link (n+1) f) (e : f n = 2) : Top n f := by
  cases n with
  | zero => exact fun j hj => absurd hj (by omega)
  | succ n =>
    have z := (h.tie n (by omega)).2 e
    intro j hj
    by_cases k : j = n
    · rw [k, if_pos rfl]; exact z
    · rw [if_neg (by omega)]; exact zero_below n h.down (.inr z) j (by omega)

theorem count_zero (h : Link n f) : count n f = 0 ↔ Zero n f := by
  cases n with
  | zero => exact ⟨fun _ j hj => absurd hj (by omega),fun _ => rfl⟩
  | succ n =>
    have le := count_le n h.down
    constructor
    · intro z
      rcases count_cases (h.low n (by omega)) with ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩
      · intro j hj
        by_cases k : j = n
        · rw [k]; exact x
        · exact zero_below n h (.inl x) j (by omega)
      all_goals omega
    · intro z
      have := z n (by omega)
      rcases count_cases (h.low n (by omega)) with ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ <;> omega

theorem count_top (h : Link n f) : count n f = far n ↔ Top n f := by
  cases n with
  | zero => exact ⟨fun _ j hj => absurd hj (by omega),fun _ => rfl⟩
  | succ n =>
    have le := count_le n h.down
    have l : far (n+1) = 2 * far n + 4 := rfl
    constructor
    · intro z
      rcases count_cases (h.low n (by omega)) with ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩
      · omega
      · omega
      · omega
      · omega
      · intro j hj
        by_cases k : j = n
        · rw [k, if_pos rfl]; exact x
        · rw [if_neg (by omega)]; exact zero_below n h (.inr x) j (by omega)
    · intro z
      have := z n (by omega)
      rw [if_pos rfl] at this
      rcases count_cases (h.low n (by omega)) with ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ | ⟨x,e⟩ <;> omega

theorem count_inj : ∀ n, Link n f → Link n g → count n f = count n g → ∀ j, j < n → f j = g j
  | 0, _, _, _, j, hj => absurd hj (by omega)
  | n+1, a, b, e, j, hj => by
    have lf := count_le n a.down; have lg := count_le n b.down
    have fin : f n = g n → (∀ j, j < n → f j = g j) → f j = g j := by
      intro x y
      by_cases k : j = n
      · rw [k]; exact x
      · exact y j (by omega)
    rcases count_cases (a.low n (by omega)) with ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ <;>
    rcases count_cases (b.low n (by omega)) with ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ <;>
    first
    | exact fin (x.trans y.symm) fun j hj =>
        (zero_below n a (.inl x) j hj).trans (zero_below n b (.inl y) j hj).symm
    | exact fin (x.trans y.symm) fun j hj =>
        (zero_below n a (.inr x) j hj).trans (zero_below n b (.inr y) j hj).symm
    | exact fin (x.trans y.symm) fun j hj => (top_below a x j hj).trans (top_below b y j hj).symm
    | exact fin (x.trans y.symm) (count_inj n a.down b.down (by omega))
    | (exfalso; omega)

theorem near_count : ∀ n, Link n f → Link n g → Near n f g →
    count n g = count n f + 1 ∨ count n f = count n g + 1
  | 0, _, _, h => by obtain ⟨i,hi,_⟩ := h; exact absurd hi (by omega)
  | n+1, a, b, h => by
    obtain ⟨i,hi,one,rest⟩ := h
    have lf := count_le n a.down; have lg := count_le n b.down
    by_cases k : i = n
    · subst k
      have e : count i g = count i f := count_same i fun j hj => rest j (by omega) (by omega)
      have zf : f i = 0 ∨ f i = 4 → count i f = 0 := fun h => (count_zero a.down).2 (zero_below i a h)
      have zg : g i = 0 ∨ g i = 4 → count i g = 0 := fun h => (count_zero b.down).2 (zero_below i b h)
      have tf : f i = 2 → count i f = far i := fun h => (count_top a.down).2 (top_below a h)
      have tg : g i = 2 → count i g = far i := fun h => (count_top b.down).2 (top_below b h)
      rcases count_cases (a.low i (by omega)) with ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ <;>
      rcases count_cases (b.low i (by omega)) with ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ <;>
      omega
    · have eq : g n = f n := rest n (by omega) (by omega)
      have ih := near_count n a.down b.down
        ⟨i,by omega,one,fun j hj ne => rest j (by omega) ne⟩
      have off : f i = g i → False := by omega
      rcases count_cases (a.low n (by omega)) with ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ <;>
      rcases count_cases (b.low n (by omega)) with ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ <;>
      first
      | exact (off ((zero_below n a (.inl x) i (by omega)).trans
          (zero_below n b (.inl y) i (by omega)).symm)).elim
      | exact (off ((zero_below n a (.inr x) i (by omega)).trans
          (zero_below n b (.inr y) i (by omega)).symm)).elim
      | exact (off ((top_below a x i (by omega)).trans (top_below b y i (by omega)).symm)).elim
      | omega

theorem count_near : ∀ n, Link n f → Link n g →
    (count n g = count n f + 1 ∨ count n f = count n g + 1) → Near n f g
  | 0, _, _, h => by
    have : count 0 f = 0 := rfl
    have : count 0 g = 0 := rfl
    omega
  | n+1, a, b, h => by
    have lf := count_le n a.down; have lg := count_le n b.down
    have up : f n = g n → Near n f g → Near (n+1) f g := by
      intro e k
      obtain ⟨i,hi,one,rest⟩ := k
      refine ⟨i,by omega,one,fun j hj ne => ?_⟩
      by_cases k : j = n
      · rw [k]; exact e.symm
      · exact rest j (by omega) ne
    have turn : (g n = f n + 1 ∨ f n = g n + 1) → (∀ j, j < n → f j = g j) → Near (n+1) f g :=
      fun one x => ⟨n,by omega,one,fun j hj ne => (x j (by omega)).symm⟩
    have zero : Zero n f → Zero n g → ∀ j, j < n → f j = g j :=
      fun x y j hj => (x j hj).trans (y j hj).symm
    have top : Top n f → Top n g → ∀ j, j < n → f j = g j :=
      fun x y j hj => (x j hj).trans (y j hj).symm
    have zf := count_zero a.down; have zg := count_zero b.down
    have tf := count_top a.down; have tg := count_top b.down
    rcases count_cases (a.low n (by omega)) with ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ | ⟨x,p⟩ <;>
    rcases count_cases (b.low n (by omega)) with ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ | ⟨y,q⟩ <;>
    first
    | (exfalso; omega)
    | exact up (by omega) (count_near n a.down b.down (by omega))
    | exact turn (by omega) (zero (zero_below n a (.inl x)) (zg.1 (by omega)))
    | exact turn (by omega) (zero (zf.1 (by omega)) (zero_below n b (.inl y)))
    | exact turn (by omega) (zero (zero_below n a (.inr x)) (zg.1 (by omega)))
    | exact turn (by omega) (zero (zf.1 (by omega)) (zero_below n b (.inr y)))
    | exact turn (by omega) (top (top_below a x) (tg.1 (by omega)))
    | exact turn (by omega) (top (tf.1 (by omega)) (top_below b y))

theorem link_set (h : Link n f) {a : Nat} (ok : a = 1 ∨ a = 3 ∨ ((a = 0 ∨ a = 4) ∧ Zero n f) ∨
    (a = 2 ∧ Top n f)) : Link (n+1) (set f n a) := by
  have at_n : set f n a n = a := if_pos rfl
  have off : ∀ j, j < n → set f n a j = f j := fun j hj => if_neg (by omega)
  constructor
  · intro i hi
    by_cases k : i = n
    · rw [k, at_n]; omega
    · rw [off i (by omega)]; exact h.low i (by omega)
  · intro i hi
    rw [off i (by omega)]
    by_cases k : i + 1 = n
    · rw [k, at_n]
      rcases ok with e | e | ⟨e,z⟩ | ⟨e,z⟩
      · omega
      · omega
      · have := z i (by omega); omega
      · have := z i (by omega); rw [if_pos k] at this; omega
    · rw [off (i+1) (by omega)]; exact h.tie i (by omega)

theorem count_onto : ∀ n r, r ≤ far n → ∃ f, Link n f ∧ count n f = r
  | 0, r, h => ⟨fun _ => 0,⟨fun _ _ => by omega,fun _ hi => absurd hi (by omega)⟩,by
      have : far 0 = 0 := rfl
      have : count 0 (fun _ => 0) = 0 := rfl
      omega⟩
  | n+1, r, h => by
    have l : far (n+1) = 2 * far n + 4 := rfl
    have off : ∀ (f : Nat → Nat) a, count n (set f n a) = count n f := fun f a =>
      count_same n fun j hj => if_neg (by omega)
    have at_n : ∀ (f : Nat → Nat) a, set f n a n = a := fun f a => if_pos rfl
    have val : ∀ (f : Nat → Nat) a, a ≤ 4 → Link n f → _ := fun f a le _ =>
      count_cases (n := n) (f := set f n a) (by rw [at_n]; exact le)
    have pick : ∀ s a, s ≤ far n → a ≤ 4 → (a = 1 ∨ a = 3 ∨ ((a = 0 ∨ a = 4) ∧ s = 0) ∨
        (a = 2 ∧ s = far n)) →
        (a = 0 ∧ r = 0 ∨ a = 1 ∧ r = s + 1 ∨ a = 2 ∧ r = far n + 2 ∨ a = 3 ∧ r = 2 * far n + 3 - s ∨
          a = 4 ∧ r = 2 * far n + 4) → ∃ f, Link (n+1) f ∧ count (n+1) f = r := by
      intro s a hs ha ok hit
      obtain ⟨f,lf,e⟩ := count_onto n s hs
      refine ⟨set f n a,link_set lf ?_,?_⟩
      · rcases ok with k | k | ⟨k,z⟩ | ⟨k,z⟩
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl ⟨k,(count_zero lf).1 (e.trans z)⟩))
        · exact .inr (.inr (.inr ⟨k,(count_top lf).1 (e.trans z)⟩))
      · have v := count_cases (n := n) (f := set f n a) (by rw [at_n]; exact ha)
        rw [at_n, off, e] at v
        omega
    by_cases a0 : r = 0
    · exact pick 0 0 (by omega) (by omega) (by omega) (by omega)
    · by_cases a1 : r ≤ far n + 1
      · exact pick (r-1) 1 (by omega) (by omega) (by omega) (by omega)
      · by_cases a2 : r = far n + 2
        · exact pick (far n) 2 (by omega) (by omega) (by omega) (by omega)
        · by_cases a3 : r ≤ 2 * far n + 3
          · exact pick (2 * far n + 3 - r) 3 (by omega) (by omega) (by omega) (by omega)
          · exact pick 0 4 (by omega) (by omega) (by omega) (by omega)

end

section
variable {n : Nat} {p q : Fin n → Nat}

/-- Bars 0 to n-1 with five places. A bar at place 0 or 4 needs the bar before it at 0. A bar at
place 2 needs the bar before it at 4. No other bars touch. -/
def chain (n : Nat) : Machine (Fin n) where
  top _ := 4
  ok i j a b := j.val + 1 = i.val → (a = 0 ∨ a = 4 → b = 0) ∧ (a = 2 → b = 4)

theorem chain_legal : (chain n).Legal p ↔ Link n (ext p) := by
  constructor
  · intro h
    constructor
    · intro i hi; rw [ext_lt p hi]; exact h.low ⟨i,hi⟩
    · intro i hi
      rw [ext_lt p hi, ext_lt p (by omega : i < n)]
      exact h.fit ⟨i+1,hi⟩ ⟨i,by omega⟩
        (fun e => by have := congrArg Fin.val e; simp at this) rfl
  · intro h
    constructor
    · intro i; have := h.low i.val i.isLt; rw [ext_fin] at this; exact this
    · intro i j _ k
      have g := h.tie j.val (by omega)
      rw [k, ext_fin, ext_fin] at g
      exact g

/-- The number of a pose on the track of the chain. -/
def mark (p : Fin n → Nat) : Nat := count n (ext p)

/-- **The chain has a single track.** The numbers of the legal poses are 0 to 2^(n+2)-4, each
exactly once, and one step leads exactly to the neighbouring numbers. -/
theorem chain_path (n : Nat) :
    (∀ p, (chain n).Legal p → mark p ≤ 4 * (2^n - 1)) ∧
    (∀ p q, (chain n).Legal p → (chain n).Legal q → mark p = mark q → p = q) ∧
    (∀ r, r ≤ 4 * (2^n - 1) → ∃ p, (chain n).Legal p ∧ mark p = r) ∧
    (∀ p q, (chain n).Legal p → (chain n).Legal q →
      ((∃ i, Slide i p q) ↔ mark q = mark p + 1 ∨ mark p = mark q + 1)) := by
  have l := far_pow n
  refine ⟨?_,?_,?_,?_⟩
  · intro p lp
    have := count_le n (chain_legal.1 lp)
    unfold mark
    omega
  · intro p q lp lq h
    funext i
    have := count_inj n (chain_legal.1 lp) (chain_legal.1 lq) h i.val i.isLt
    rwa [ext_fin, ext_fin] at this
  · intro r hr
    obtain ⟨f,a,h⟩ := count_onto n r (by omega)
    have same : ∀ j, j < n → ext (fun i : Fin n => f i.val) j = f j := fun j hj => ext_lt _ hj
    refine ⟨fun i => f i.val,chain_legal.2 ?_,(count_same n same).trans h⟩
    constructor
    · intro i hi; rw [same i hi]; exact a.low i hi
    · intro i hi; rw [same i (by omega), same (i+1) hi]; exact a.tie i hi
  · intro p q lp lq
    rw [slide_near]
    exact ⟨near_count n (chain_legal.1 lp) (chain_legal.1 lq),
      count_near n (chain_legal.1 lp) (chain_legal.1 lq)⟩

theorem mark_moves {m : Nat} (h : Moves (chain n) p m q) :
    mark q ≤ mark p + m ∧ mark p ≤ mark q + m := by
  induction h with
  | stop => omega
  | slide lp lq s _ ih =>
    have := ((chain_path n).2.2.2 _ _ lp lq).1 ⟨_,s⟩
    omega

theorem mark_play (lq : (chain n).Legal q) : ∀ m p, (chain n).Legal p →
    mark q = mark p + m → Moves (chain n) p m q
  | 0, p, lp, e => by
    have : p = q := (chain_path n).2.1 p q lp lq e.symm
    rw [this]; exact .stop q
  | m+1, p, lp, e => by
    have top := (chain_path n).1 q lq
    obtain ⟨t,lt,h⟩ := (chain_path n).2.2.1 (mark p + 1) (by omega)
    obtain ⟨i,s⟩ := ((chain_path n).2.2.2 p t lp lt).2 (.inl h)
    exact .slide lp lt s (mark_play lq m t lt (by omega))

/-- Only the last bar at place 4. -/
def lastFour (n : Nat) : Fin n → Nat := fun i => if i.val + 1 = n then 4 else 0

/-- **Exact length of the chain.** Every bar touches at most its two neighbours, and the shortest
play from all bars at 0 to only the last bar at 4 has 4(2^n-1) moves. -/
theorem chain_length (n : Nat) : Distance (chain n) (allOut n) (lastFour n) (4 * (2^n - 1)) := by
  have l := far_pow n
  have za : Link n (ext (allOut n)) := by
    constructor
    · intro i hi; rw [ext_lt _ hi]; exact Nat.zero_le _
    · intro i hi
      rw [ext_lt _ hi, ext_lt _ (by omega : i < n)]
      exact ⟨fun _ => rfl,fun h => absurd h (by unfold allOut; omega)⟩
  have tb : Top n (ext (lastFour n)) := fun j hj => by rw [ext_lt _ hj]; rfl
  have lb : Link n (ext (lastFour n)) := by
    constructor
    · intro i hi; rw [tb i hi]; split <;> omega
    · intro i hi
      have e : ext (lastFour n) i = 0 := by rw [tb i (by omega), if_neg (by omega)]
      have d : ext (lastFour n) (i+1) = 0 ∨ ext (lastFour n) (i+1) = 4 := by
        rw [tb (i+1) hi]; split
        · exact .inr rfl
        · exact .inl rfl
      exact ⟨fun _ => e,fun h => by omega⟩
  have a : mark (allOut n) = 0 := (count_zero za).2 fun j hj => by rw [ext_lt _ hj]; rfl
  have b : mark (lastFour n) = far n := (count_top lb).2 tb
  refine ⟨mark_play (chain_legal.2 lb) _ _ (chain_legal.2 za) (by omega),?_⟩
  intro k m
  have := mark_moves m
  omega

end

end LongPlays
