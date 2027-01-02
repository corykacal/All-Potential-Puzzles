-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import PairGates
import LongPlays
/-!
How many separate pieces straight bars with two places can have.

Prepend `PairGates.lean` and `LongPlays.lean`.

* `split_ring`: if no play joins two legal poses, some of the bars that stand differently form a
  ring of at most n contacts in which every bar waits for the next one.
* `split_pair`: then two of these bars are tied. Tied bars agree with each other in the same way in
  every legal pose of the whole machine, and no play moves them (`tied_stays`).
* `split_iff`: so two legal poses are joined exactly if no two tied bars stand differently.
* `pieces_le`: among n bars, legal poses no two of which are joined number at most 2^(n/2).
* `pieces_reached`: pairs of bars that must agree have that many.
-/

namespace SeparateWorlds

open PairGates LongPlays

/-! ## Counting -/

theorem pigeon : ∀ n (g : Nat → Nat), (∀ a, a ≤ n → g a < n) →
    ∃ a b, a < b ∧ b ≤ n ∧ g a = g b
  | 0, g, h => absurd (h 0 (Nat.le_refl 0)) (by omega)
  | n+1, g, h => by
    by_cases k : ∃ a, a ≤ n ∧ g a = g (n+1)
    · obtain ⟨a,ha,e⟩ := k
      exact ⟨a,n+1,by omega,Nat.le_refl _,e⟩
    · have k' : ∀ a, a ≤ n → g a ≠ g (n+1) := fun a ha e => k ⟨a,ha,e⟩
      obtain ⟨a,b,ab,hb,e⟩ := pigeon n (fun a => if g a = n then g (n+1) else g a) (by
        intro a ha
        have h1 := h a (by omega)
        have h2 := h (n+1) (Nat.le_refl _)
        have h3 := k' a ha
        show (if g a = n then g (n+1) else g a) < n
        split <;> omega)
      refine ⟨a,b,ab,by omega,?_⟩
      have h1 := k' a (by omega)
      have h2 := k' b hb
      split at e <;> split at e <;> omega

theorem first_meet {g : Nat → Nat} : ∀ K a b, b ≤ K → a < b → g a = g b →
    ∃ a b, a < b ∧ b ≤ K ∧ g a = g b ∧ ∀ x y, x < y → y < b → g x ≠ g y
  | 0, a, b, h, h', _ => absurd h' (by omega)
  | K+1, a, b, h, h', e => by
    by_cases k : ∃ x y, x < y ∧ y < b ∧ g x = g y
    · obtain ⟨x,y,xy,yb,e'⟩ := k
      obtain ⟨a,b,h1,h2,h3⟩ := first_meet K x y (by omega) xy e'
      exact ⟨a,b,h1,by omega,h3⟩
    · exact ⟨a,b,h',h,e,fun x y xy yb e' => k ⟨x,y,xy,yb,e'⟩⟩

/-- The number with the digits `c 0, c 1, ...` in base two. -/
def code (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => code c m + c m * 2^m

theorem code_lt {c : Nat → Nat} : ∀ m, (∀ s, s < m → c s ≤ 1) → code c m < 2^m
  | 0, _ => Nat.one_pos
  | m+1, h => by
    have a := code_lt m fun s hs => h s (by omega)
    have b := h m (by omega)
    have d : c m * 2^m ≤ 1 * 2^m := Nat.mul_le_mul_right _ b
    unfold code
    rw [Nat.pow_succ]; omega

theorem code_inj {c d : Nat → Nat} : ∀ m, (∀ s, s < m → c s ≤ 1) → (∀ s, s < m → d s ≤ 1) →
    code c m = code d m → ∀ s, s < m → c s = d s
  | 0, _, _, _, s, hs => absurd hs (by omega)
  | m+1, hc, hd, e, s, hs => by
    have a := code_lt m fun s hs => hc s (by omega)
    have b := code_lt m fun s hs => hd s (by omega)
    have cm := hc m (by omega)
    have dm := hd m (by omega)
    unfold code at e
    have same : c m = d m := by
      have x : c m = 0 ∨ c m = 1 := by omega
      have y : d m = 0 ∨ d m = 1 := by omega
      cases x with
      | inl x => cases y with
        | inl y => omega
        | inr y => rw [x, y] at e; omega
      | inr x => cases y with
        | inl y => rw [x, y] at e; omega
        | inr y => omega
    by_cases k : s = m
    · rw [k]; exact same
    · rw [same] at e
      exact code_inj m (fun s hs => hc s (by omega)) (fun s hs => hd s (by omega)) (by omega)
        s (by omega)

theorem digits_eq : ∀ m x y, x < 2^m → y < 2^m → (∀ s, s < m → x / 2^s % 2 = y / 2^s % 2) → x = y
  | 0, x, y, hx, hy, _ => by rw [Nat.pow_zero] at hx hy; omega
  | m+1, x, y, hx, hy, h => by
    have a := h 0 (by omega)
    rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at a
    have b := digits_eq m (x/2) (y/2) (by rw [Nat.pow_succ] at hx; omega)
      (by rw [Nat.pow_succ] at hy; omega) fun s hs => by
        have := h (s+1) (by omega)
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
        exact this
    omega

section
variable {n : Nat} {M : Machine (Fin n)} {p q r s : Fin n → Nat}

/-! ## Rings of waiting bars -/

/-- Bar `i` at `a` and bar `j` at `b` may not occur together. -/
def Blocked (M : Machine (Fin n)) (i j : Fin n) (a b : Nat) : Prop :=
  ¬ (M.ok i j a b ∧ M.ok j i b a)

/-- `m` different bars in a ring. Each stands differently in `p` and `q`, and it cannot take its
place of `q` while the next bar keeps its place of `p`. -/
structure Ring (M : Machine (Fin n)) (p q : Fin n → Nat) (m : Nat) (f : Nat → Fin n) : Prop where
  least : 2 ≤ m
  most : m ≤ n
  closed : f m = f 0
  apart : ∀ x y, x < y → y < m → f x ≠ f y
  next : ∀ s, s < m → f s ≠ f (s+1)
  moved : ∀ s, p (f s) ≠ q (f s)
  waits : ∀ s, s < m → Blocked M (f s) (f (s+1)) (q (f s)) (p (f (s+1)))

/-- If no bar can go home, the bars that are not home contain a ring. -/
theorem stuck_ring (ne : ∃ i, p i ≠ q i)
    (stuck : ∀ i, p i ≠ q i → ∃ j, i ≠ j ∧ p j ≠ q j ∧ Blocked M i j (q i) (p j)) :
    ∃ m f, Ring M p q m f := by
  obtain ⟨i0,h0⟩ := ne
  have : ∃ g : Fin n → Fin n, ∀ i, p i ≠ q i → i ≠ g i ∧ p (g i) ≠ q (g i) ∧
      Blocked M i (g i) (q i) (p (g i)) := by
    refine ⟨fun i => if h : p i ≠ q i then Classical.choose (stuck i h) else i,?_⟩
    intro i h
    dsimp only
    rw [dif_pos h]
    exact Classical.choose_spec (stuck i h)
  obtain ⟨g,hg⟩ := this
  let orb : Nat → Fin n := fun a => Nat.rec i0 (fun _ x => g x) a
  have step : ∀ a, orb (a+1) = g (orb a) := fun _ => rfl
  have mem : ∀ a, p (orb a) ≠ q (orb a) := by
    intro a
    induction a with
    | zero => exact h0
    | succ a ih => rw [step]; exact (hg _ ih).2.1
  obtain ⟨a,b,ab,bn,e⟩ := pigeon n (fun a => (orb a).val) fun a _ => (orb a).isLt
  obtain ⟨a,b,ab,bn,e,first⟩ := first_meet (g := fun a => (orb a).val) n a b bn ab e
  have two : b ≠ a+1 := by
    intro k
    have := (hg _ (mem a)).1
    rw [← step, ← k] at this
    exact this (Fin.ext e)
  refine ⟨b-a,fun s => orb (a+s),⟨by omega,by omega,?_,?_,?_,fun s => mem _,?_⟩⟩
  · show orb (a+(b-a)) = orb (a+0)
    have : a+(b-a) = b := by omega
    rw [this]; exact (Fin.ext e).symm
  · intro x y xy ym k
    exact first (a+x) (a+y) (by omega) (by omega) (congrArg Fin.val k)
  · intro s _
    exact (hg _ (mem (a+s))).1
  · intro s _
    exact (hg _ (mem (a+s))).2.2

/-- **A ring or a play.** -/
theorem split_ring (two : ∀ i, M.top i ≤ 1) (lq : M.Legal q) : ∀ d p, M.Legal p →
    gap n (ext p) (ext q) = d → Steps M p q ∨ ∃ m f, Ring M p q m f
  | 0, p, _, e => by
    left
    have : p = q := by
      funext i
      have := gap_zero n e i.val i.isLt
      rwa [ext_fin, ext_fin] at this
    rw [this]; exact .stop q
  | d+1, p, lp, e => by
    by_cases h : ∃ i t, M.Legal t ∧ Slide i p t ∧ p i ≠ q i ∧ t i = q i
    · obtain ⟨i,t,lt,s,ne,eq⟩ := h
      have drop := gap_drop (f := ext p) (g := ext q) (h := ext t) n i.isLt (by
        intro j hj ne
        rw [ext_lt _ hj, ext_lt _ hj]
        exact s.rest ⟨j,hj⟩ fun e => ne (congrArg Fin.val e))
        (by rw [ext_fin, ext_fin]; exact ne) (by rw [ext_fin, ext_fin]; exact eq)
      cases split_ring two lq d t lt (by omega) with
      | inl a => exact .inl (.slide lp lt s a)
      | inr a =>
        obtain ⟨m,f,R⟩ := a
        have same : ∀ x, t (f x) = p (f x) := fun x =>
          s.rest _ fun k => R.moved x (by rw [k]; exact eq)
        refine .inr ⟨m,f,⟨R.least,R.most,R.closed,R.apart,R.next,?_,?_⟩⟩
        · intro x; rw [← same]; exact R.moved x
        · intro x hx; rw [← same]; exact R.waits x hx
    · right
      refine stuck_ring ?_ ?_
      · refine Classical.byContradiction fun k => ?_
        have : p = q := funext fun i => Classical.byContradiction fun ne => k ⟨i,ne⟩
        rw [this, gap_self] at e
        exact absurd e (by omega)
      · intro i ne
        refine Classical.byContradiction fun k => h ?_
        have free : ∀ j, i ≠ j → M.ok i j (q i) (p j) ∧ M.ok j i (p j) (q i) := by
          intro j ij
          by_cases same : p j = q j
          · rw [same]; exact ⟨lq.fit i j ij,lq.fit j i ij.symm⟩
          · exact Classical.byContradiction fun b => k ⟨j,ij,same,b⟩
        have hi := two i; have a := lp.low i; have b := lq.low i
        refine ⟨i,fun x => if x = i then q i else p x,⟨?_,?_⟩,⟨?_,?_⟩,ne,if_pos rfl⟩
        · intro x
          show (if x = i then q i else p x) ≤ M.top x
          split
          · rename_i k; rw [k]; exact b
          · exact lp.low x
        · intro x y xy
          show M.ok x y (if x = i then q i else p x) (if y = i then q i else p y)
          by_cases u : x = i <;> by_cases v : y = i
          · exact absurd (u.trans v.symm) xy
          · rw [if_pos u, if_neg v, u]; exact (free y (by rw [← u]; exact xy)).1
          · rw [if_neg u, if_pos v, v]; exact (free x (by rw [← v]; exact xy.symm)).2
          · rw [if_neg u, if_neg v]; exact lp.fit x y xy
        · show (if i = i then q i else p i) = p i + 1 ∨ p i = (if i = i then q i else p i) + 1
          rw [if_pos rfl]; omega
        · intro j ji
          exact if_neg ji

/-! ## Tied bars -/

/-- Two different bars are tied if any two legal poses agree on both or differ on both. -/
def Tied (M : Machine (Fin n)) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∀ r s, M.Legal r → M.Legal s → (r i = s i ↔ r j = s j)

theorem tied_slide {i j k : Fin n} (h : Tied M i j) (lp : M.Legal p) (lq : M.Legal q)
    (a : Slide k p q) : p i = q i := by
  by_cases e : i = k
  · have := a.rest j (fun f => h.1 (e.trans f.symm))
    exact (h.2 p q lp lq).2 this.symm
  · exact (a.rest i e).symm

/-- A tied bar never moves. -/
theorem tied_stays {i j : Fin n} (h : Tied M i j) (a : Steps M p q) : p i = q i := by
  induction a with
  | stop => rfl
  | slide lp lq s _ ih => exact (tied_slide h lp lq s).trans ih

/-- In a ring every bar is tied to the next. -/
theorem ring_tied (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lq : M.Legal q) {m : Nat}
    {f : Nat → Fin n} (R : Ring M p q m f) : Tied M (f 0) (f 1) := by
  have push : ∀ r, M.Legal r → ∀ s, s < m → r (f s) = q (f s) → r (f (s+1)) = q (f (s+1)) := by
    intro r lr s hs e
    have a := R.waits s hs
    have b := R.moved (s+1)
    have c : r (f (s+1)) ≠ p (f (s+1)) := by
      intro k
      apply a
      rw [← e, ← k]
      exact ⟨lr.fit _ _ (R.next s hs),lr.fit _ _ (R.next s hs).symm⟩
    have h1 := two (f (s+1)); have h2 := lr.low (f (s+1))
    have h3 := lp.low (f (s+1)); have h4 := lq.low (f (s+1))
    omega
  have go : ∀ r, M.Legal r → r (f 1) = q (f 1) → ∀ s, s < m → r (f (s+1)) = q (f (s+1)) := by
    intro r lr e s
    induction s with
    | zero => exact fun _ => e
    | succ s ih => exact fun hs => push r lr (s+1) hs (ih (by omega))
  have all : ∀ r, M.Legal r → (r (f 0) = q (f 0) ↔ r (f 1) = q (f 1)) := by
    intro r lr
    constructor
    · exact push r lr 0 (by have := R.least; omega)
    · intro e
      have hm := R.least
      have := go r lr e (m-1) (by omega)
      have k : m-1+1 = m := by omega
      rw [k, R.closed] at this
      exact this
  refine ⟨R.next 0 (by have := R.least; omega),?_⟩
  intro r s lr ls
  have a := all r lr; have b := all s ls
  have h1 := two (f 0); have h2 := two (f 1)
  have r0 := lr.low (f 0); have r1 := lr.low (f 1)
  have s0 := ls.low (f 0); have s1 := ls.low (f 1)
  have q0 := lq.low (f 0); have q1 := lq.low (f 1)
  constructor
  · intro e
    by_cases k : r (f 0) = q (f 0)
    · rw [a.1 k, b.1 (e.symm.trans k)]
    · have x : r (f 1) ≠ q (f 1) := fun h => k (a.2 h)
      have y : s (f 1) ≠ q (f 1) := fun h => k (e.trans (b.2 h))
      omega
  · intro e
    by_cases k : r (f 1) = q (f 1)
    · rw [a.2 k, b.2 (e.symm.trans k)]
    · have x : r (f 0) ≠ q (f 0) := fun h => k (a.1 h)
      have y : s (f 0) ≠ q (f 0) := fun h => k (e.trans (b.1 h))
      omega

/-- A ring proves that no play joins the two poses. -/
theorem ring_splits (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lq : M.Legal q) {m : Nat}
    {f : Nat → Fin n} (R : Ring M p q m f) : ¬ Steps M p q :=
  fun a => R.moved 0 (tied_stays (ring_tied two lp lq R) a)

/-- **Two tied bars.** Poses that no play joins stand differently on two tied bars. -/
theorem split_pair (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lq : M.Legal q)
    (h : ¬ Steps M p q) : ∃ i j, Tied M i j ∧ p i ≠ q i ∧ p j ≠ q j := by
  cases split_ring two lq _ p lp rfl with
  | inl a => exact absurd a h
  | inr a =>
    obtain ⟨m,f,R⟩ := a
    exact ⟨f 0,f 1,ring_tied two lp lq R,R.moved 0,R.moved 1⟩

theorem split_iff (two : ∀ i, M.top i ≤ 1) (lp : M.Legal p) (lq : M.Legal q) :
    Steps M p q ↔ ∀ i j, Tied M i j → p i = q i := by
  constructor
  · exact fun a i j h => tied_stays h a
  · intro h
    refine Classical.byContradiction fun k => ?_
    obtain ⟨i,j,t,ne,_⟩ := split_pair two lp lq k
    exact ne (h i j t)

/-! ## The number of pieces -/

/-- `m` disjoint pairs of tied bars. -/
structure Pairs (M : Machine (Fin n)) (m : Nat) (g : Nat → Fin n) : Prop where
  apart : ∀ x y, x < y → y < 2*m → g x ≠ g y
  tied : ∀ s, s < m → Tied M (g (2*s)) (g (2*s+1))

theorem pairs_le {m : Nat} {g : Nat → Fin n} (P : Pairs M m g) : m ≤ n/2 := by
  refine Classical.byContradiction fun k => ?_
  obtain ⟨a,b,ab,bn,e⟩ := pigeon n (fun a => (g a).val) fun a _ => (g a).isLt
  exact P.apart a b ab (by omega) (Fin.ext e)

/-- A largest family of disjoint tied pairs meets every tied pair. -/
theorem full_pairs : ∀ d m (g : Nat → Fin n), Pairs M m g → n ≤ d + m →
    ∃ m g, Pairs M m g ∧ ∀ i j, Tied M i j → ∃ x, x < 2*m ∧ (g x = i ∨ g x = j)
  | 0, m, g, P, h => ⟨m,g,P,fun i => absurd (pairs_le P) (by have := i.isLt; omega)⟩
  | d+1, m, g, P, h => by
    by_cases k : ∀ i j, Tied M i j → ∃ x, x < 2*m ∧ (g x = i ∨ g x = j)
    · exact ⟨m,g,P,k⟩
    · have : ∃ i j, Tied M i j ∧ ∀ x, x < 2*m → g x ≠ i ∧ g x ≠ j := by
        refine Classical.byContradiction fun c => k fun i j t => ?_
        refine Classical.byContradiction fun c' => c ⟨i,j,t,fun x hx => ⟨?_,?_⟩⟩
        · exact fun e => c' ⟨x,hx,.inl e⟩
        · exact fun e => c' ⟨x,hx,.inr e⟩
      obtain ⟨i,j,t,new⟩ := this
      refine full_pairs d (m+1) (fun x => if x < 2*m then g x else if x = 2*m then i else j)
        ⟨?_,?_⟩ (by omega)
      · intro x y xy hy
        show (if x < 2*m then g x else if x = 2*m then i else j) ≠
          (if y < 2*m then g y else if y = 2*m then i else j)
        by_cases hy' : y < 2*m
        · rw [if_pos hy', if_pos (by omega)]; exact P.apart x y xy hy'
        · rw [if_neg hy']
          by_cases hx : x < 2*m
          · rw [if_pos hx]
            split
            · exact (new x hx).1
            · exact (new x hx).2
          · rw [if_neg hx, if_pos (by omega), if_neg (by omega)]; exact t.1
      · intro s hs
        show Tied M (if 2*s < 2*m then g (2*s) else if 2*s = 2*m then i else j)
          (if 2*s+1 < 2*m then g (2*s+1) else if 2*s+1 = 2*m then i else j)
        by_cases k : s < m
        · rw [if_pos (by omega), if_pos (by omega)]; exact P.tied s k
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; exact t

/-- Every machine with two places per bar has at most n/2 bars whose places name the piece. -/
theorem names (M : Machine (Fin n)) (pos : 0 < n) (two : ∀ i, M.top i ≤ 1) : ∃ m, m ≤ n/2 ∧
    ∃ g : Nat → Fin n, ∀ p q, M.Legal p → M.Legal q →
      (Steps M p q ↔ ∀ s, s < m → p (g s) = q (g s)) := by
  obtain ⟨m,g,P,full⟩ := full_pairs (M := M) n 0 (fun _ => ⟨0,pos⟩)
    ⟨fun x y _ h => absurd h (by omega),fun s h => absurd h (by omega)⟩ (by omega)
  refine ⟨m,pairs_le P,fun s => g (2*s),fun p q lp lq => ⟨?_,?_⟩⟩
  · exact fun a s hs => tied_stays (P.tied s hs) a
  · intro h
    rw [split_iff two lp lq]
    intro i j t
    obtain ⟨x,hx,e⟩ := full i j t
    have both : p (g x) = q (g x) := by
      have hs : x/2 < m := by omega
      have a := h (x/2) hs
      by_cases even : x % 2 = 0
      · have : 2*(x/2) = x := by omega
        dsimp only at a
        rwa [this] at a
      · have b := ((P.tied (x/2) hs).2 p q lp lq).1 a
        have : 2*(x/2)+1 = x := by omega
        rwa [this] at b
    cases e with
    | inl e => rw [← e]; exact both
    | inr e => rw [t.2 p q lp lq, ← e]; exact both

/-- **At most 2^(n/2) pieces.** -/
theorem pieces_le (M : Machine (Fin n)) (two : ∀ i, M.top i ≤ 1) (N : Nat)
    (e : Fin N → Fin n → Nat) (legal : ∀ x, M.Legal (e x))
    (apart : ∀ x y, x ≠ y → ¬ Steps M (e x) (e y)) : N ≤ 2^(n/2) := by
  by_cases pos : n = 0
  · subst pos
    refine Classical.byContradiction fun k => ?_
    have big : 1 < N := by simpa using k
    refine apart ⟨0,by omega⟩ ⟨1,big⟩ (fun k => by simpa using congrArg Fin.val k) ?_
    have : e ⟨0,by omega⟩ = e ⟨1,big⟩ := funext fun i => absurd i.isLt (by omega)
    rw [this]; exact .stop _
  obtain ⟨m,hm,g,h⟩ := names M (by omega) two
  have small : ∀ x s, e x (g s) ≤ 1 := fun x s => Nat.le_trans ((legal x).low _) (two _)
  have : N ≤ 2^m := by
    refine Classical.byContradiction fun k => ?_
    obtain ⟨a,b,ab,bn,c⟩ := pigeon (2^m)
      (fun a => if h : a < N then code (fun s => e ⟨a,h⟩ (g s)) m else 0) (by
        intro a ha
        dsimp only
        rw [dif_pos (by omega : a < N)]
        exact code_lt m fun s _ => small _ s)
    rw [dif_pos (by omega : a < N), dif_pos (by omega : b < N)] at c
    have same := code_inj m (fun s _ => small _ s) (fun s _ => small _ s) c
    refine apart ⟨a,by omega⟩ ⟨b,by omega⟩ (fun k => ?_) ((h _ _ (legal _) (legal _)).2 same)
    have := congrArg Fin.val k
    dsimp only at this; omega
  exact Nat.le_trans this (Nat.pow_le_pow_right (by decide) hm)

end

/-- Bars 0 and 1 must agree, bars 2 and 3 must agree, and so on. -/
def couples (n : Nat) : Machine (Fin n) where
  top _ := 1
  ok i j a b := i.val/2 = j.val/2 → a = b

/-- **The number 2^(n/2) is reached.** -/
theorem pieces_reached (n : Nat) : ∃ e : Fin (2^(n/2)) → Fin n → Nat,
    (∀ x, (couples n).Legal (e x)) ∧ ∀ x y, x ≠ y → ¬ Steps (couples n) (e x) (e y) := by
  refine ⟨fun x i => x.val / 2^(i.val/2) % 2,?_,?_⟩
  · intro x
    constructor
    · intro i
      show x.val / 2^(i.val/2) % 2 ≤ 1
      omega
    · intro i j _ h
      show x.val / 2^(i.val/2) % 2 = x.val / 2^(j.val/2) % 2
      rw [h]
  · intro x y xy a
    apply xy
    apply Fin.ext
    refine digits_eq (n/2) x.val y.val x.isLt y.isLt fun s hs => ?_
    have t : Tied (couples n) ⟨2*s,by omega⟩ ⟨2*s+1,by omega⟩ := by
      refine ⟨fun k => ?_,fun r s' lr ls => ?_⟩
      · have := congrArg Fin.val k
        dsimp only at this; omega
      · have ne : (⟨2*s,by omega⟩ : Fin n) ≠ ⟨2*s+1,by omega⟩ := fun k => by
          have := congrArg Fin.val k
          dsimp only at this; omega
        have u := lr.fit _ _ ne (by show 2*s/2 = (2*s+1)/2; omega)
        have v := ls.fit _ _ ne (by show 2*s/2 = (2*s+1)/2; omega)
        rw [u, v]
    have := tied_stays t a
    have k : 2*s/2 = s := by omega
    dsimp only at this
    rwa [k] at this

end SeparateWorlds
