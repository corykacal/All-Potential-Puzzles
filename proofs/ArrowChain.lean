import PairGates
/-!
The arrow chain. For every k there is a row of k straight bars without any hidden bar whose
visible rule is exactly "at least one bar is on". Only bars at distance one or two touch, no bar
has more than four positions, and for k at least two there are 4k-4 positions in total.
See research/bars/or_bars.md for the puzzle and the proof in words.
-/

namespace PairGates

/-! ## Poses as sequences -/

section
variable {k : Nat}

/-- Entry number `n` of a pose, and 0 beyond the end. -/
def nth (p : Fin k → Nat) (n : Nat) : Nat := if h : n < k then p ⟨n,h⟩ else 0

theorem nth_fin (p : Fin k → Nat) (i : Fin k) : nth p i.val = p i := dif_pos i.isLt

theorem nth_put (p : Fin k → Nat) (i : Fin k) (a : Nat) :
    nth (put i a p) = fun n => if n = i.val then a else nth p n := by
  funext n
  unfold nth
  by_cases h : n < k
  · rw [dif_pos h,dif_pos h]
    by_cases e : n = i.val
    · have : (⟨n,h⟩ : Fin k) = i := Fin.ext e
      rw [this,put_same,if_pos e]
    · rw [put_other (fun c => e (congrArg Fin.val c)),if_neg e]
  · have : n ≠ i.val := fun e => h (e ▸ i.isLt)
    rw [dif_neg h,dif_neg h,if_neg this]

theorem nth_row (f : Nat → Nat) {n : Nat} (h : n < k) :
    nth (fun i : Fin k => f i.val) n = f n := dif_pos h

/-! ## The machine -/

/-- Number the bars from 0. From the bottom a bar has the arrows S, L, R and the on position.
The first bar has no S and no L, the second no S, the last no R. So `a + (2 - i)` is 0 at S,
1 at L and 2 at R, and on is the top. Bar i at R collides with bar i+1 at L and bar i+2 at S. -/
def arrows (k : Nat) : Machine (Fin k) where
  top i := if i.val+1 < k then 3 - (2 - i.val) else 2 - (2 - i.val)
  ok i j a b := i.val+1 < k → a + (2 - i.val) = 2 →
    (j.val = i.val+1 → b + (2 - j.val) ≠ 1) ∧ (j.val = i.val+2 → b + (2 - j.val) ≠ 0)

/-- All bars are visible and a bar is on at its top position. -/
def heads (k : Nat) : View (Fin k) (Fin k) where
  bar := id
  on i a := decide (a = (arrows k).top i)
  apart _ _ h := h

/-- The same rules for the sequence of positions. -/
structure Chain (k : Nat) (f : Nat → Nat) : Prop where
  size : ∀ n, n < k → f n + (2 - n) ≤ 3 ∧ (n+1 = k → f n + (2 - n) ≤ 2)
  near : ∀ n, n+1 < k → f n + (2 - n) = 2 → f (n+1) + (2 - (n+1)) ≠ 1
  next : ∀ n, n+2 < k → f n + (2 - n) = 2 → f (n+2) ≠ 0

/-- Bar number `n` is on. -/
def Up (k : Nat) (f : Nat → Nat) (n : Nat) : Prop :=
  (n+1 < k ∧ f n + (2 - n) = 3) ∨ (n+1 = k ∧ f n + (2 - n) = 2)

theorem arrows_legal {p : Fin k → Nat} : (arrows k).Legal p ↔ Chain k (nth p) := by
  constructor
  · intro l
    refine ⟨fun n hn => ?_,fun n hn r => ?_,fun n hn r => ?_⟩
    · have := l.low ⟨n,hn⟩
      rw [← nth_fin p] at this
      simp only [arrows] at this
      split at this <;> omega
    · have a := l.fit ⟨n,by omega⟩ ⟨n+1,hn⟩ (fun e => by have := Fin.mk.inj e; omega)
      rw [← nth_fin p,← nth_fin p] at a
      exact (a hn r).1 rfl
    · have a := l.fit ⟨n,by omega⟩ ⟨n+2,hn⟩ (fun e => by have := Fin.mk.inj e; omega)
      rw [← nth_fin p,← nth_fin p] at a
      have := (a (by show n+1 < k; omega) r).2 rfl
      intro z; apply this; show nth p (n+2) + (2 - (n+2)) = 0; omega
  · intro g
    refine ⟨fun i => ?_,fun i j _ hi r => ⟨fun e => ?_,fun e => ?_⟩⟩
    · have := g.size i.val i.isLt
      rw [← nth_fin p i]
      simp only [arrows]
      split <;> omega
    · rw [← nth_fin p] at r
      have := g.near i.val hi r
      rw [← nth_fin p j,e]; exact this
    · rw [← nth_fin p] at r
      have := g.next i.val (by have := j.isLt; omega) r
      rw [← nth_fin p j,e]; omega

theorem heads_on {p : Fin k → Nat} (i : Fin k) :
    (heads k).read p i = true ↔ Up k (nth p) i.val := by
  show decide (p i = (arrows k).top i) = true ↔ _
  rw [decide_eq_true_iff,← nth_fin p i]
  have := i.isLt
  simp only [arrows,Up]
  split <;> omega

/-- Four correct arrows always point to a bar that is on. -/
theorem chain_sound {f : Nat → Nat} (pos : 0 < k) (g : Chain k f) : ∃ n, n < k ∧ Up k f n := by
  apply Classical.byContradiction
  intro none
  have right : ∀ n, n < k → n+1 < k ∧ f n + (2 - n) = 2 := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      have s := g.size n hn
      have off : ¬Up k f n := fun u => none ⟨n,hn,u⟩
      unfold Up at off
      have a : 1 ≤ n → f n + (2 - n) ≠ 1 := by
        intro h
        have := g.near (n-1) (by omega) (ih (n-1) (by omega) (by omega)).2
        rwa [show n-1+1 = n by omega] at this
      have b : 2 ≤ n → f n ≠ 0 := by
        intro h
        have := g.next (n-2) (by omega) (ih (n-2) (by omega) (by omega)).2
        rwa [show n-2+2 = n by omega] at this
      omega
  have := right (k-1) (by omega)
  omega

/-- Changing one bar only needs a look at its neighbors. -/
theorem chain_set {f : Nat → Nat} (g : Chain k f) {n a : Nat}
    (size : a + (2 - n) ≤ 3 ∧ (n+1 = k → a + (2 - n) ≤ 2))
    (h1 : ∀ m, m+1 = n → a + (2 - n) = 1 → f m + (2 - m) ≠ 2)
    (h2 : ∀ m, m+2 = n → a = 0 → f m + (2 - m) ≠ 2)
    (h3 : n+1 < k → a + (2 - n) = 2 → f (n+1) + (2 - (n+1)) ≠ 1)
    (h4 : n+2 < k → a + (2 - n) = 2 → f (n+2) ≠ 0) :
    Chain k (fun m => if m = n then a else f m) := by
  refine ⟨?_,?_,?_⟩
  · intro m hm
    show (if m = n then a else f m) + (2 - m) ≤ 3 ∧
      (m+1 = k → (if m = n then a else f m) + (2 - m) ≤ 2)
    by_cases e : m = n
    · subst e; rw [if_pos rfl]; exact size
    · rw [if_neg e]; exact g.size m hm
  · intro m hm
    show (if m = n then a else f m) + (2 - m) = 2 →
      (if m+1 = n then a else f (m+1)) + (2 - (m+1)) ≠ 1
    by_cases e : m = n
    · subst e; rw [if_pos rfl,if_neg (by omega)]; exact h3 hm
    · rw [if_neg e]
      by_cases e' : m+1 = n
      · rw [if_pos e']; intro x y; exact h1 m e' (by rw [← e']; exact y) x
      · rw [if_neg e']; exact g.near m hm
  · intro m hm
    show (if m = n then a else f m) + (2 - m) = 2 → (if m+2 = n then a else f (m+2)) ≠ 0
    by_cases e : m = n
    · subst e; rw [if_pos rfl,if_neg (by omega)]; exact h4 hm
    · rw [if_neg e]
      by_cases e' : m+2 = n
      · rw [if_pos e']; intro x y; exact h2 m e' y x
      · rw [if_neg e']; exact g.next m hm

/-! ## Connected settings -/

/-- In a stuck pose an arrow R repeats the R before it, and an arrow L has an R two places
before it. -/
theorem chain_stuck {p : Fin k → Nat} (g : Chain k (nth p)) (st : Stuck (arrows k) (heads k) p)
    {n : Nat} (hn : n < k) :
    (1 ≤ n → n+1 < k → nth p n + (2 - n) = 2 → nth p (n-1) + (2 - (n-1)) = 2) ∧
    (2 ≤ n → nth p n = 1 → nth p (n-2) + (2 - (n-2)) = 2) := by
  have size := g.size n hn
  have sinks : 0 < nth p n → ¬Up k (nth p) n →
      ¬Chain k (fun m => if m = n then nth p n - 1 else nth p m) := by
    intro pos off g'
    have e : nth p n = p ⟨n,hn⟩ := nth_fin p ⟨n,hn⟩
    refine st ⟨n,hn⟩ (by rw [← e]; exact pos) ?_ ?_
    · rw [arrows_legal,nth_put,← e]; exact g'
    · funext v
      apply Bool.eq_iff_iff.mpr
      rw [heads_on,heads_on,nth_put,← e]
      unfold Up at off ⊢
      show ((_ ∧ (if v.val = n then _ else _) + _ = 3) ∨ (_ ∧ (if v.val = n then _ else _) + _ = 2))
        ↔ _
      by_cases h : v.val = n
      · rw [if_pos h,h]; omega
      · rw [if_neg h]
  constructor
  · intro h1 h r
    apply Classical.byContradiction
    intro no
    refine sinks (by omega) (by unfold Up; omega) (chain_set g (by omega) ?_ ?_ ?_ ?_)
    · intro m e _; rw [show m = n-1 by omega]; exact no
    · intro m e z; omega
    · intro _ z; omega
    · intro _ z; omega
  · intro h2 l
    apply Classical.byContradiction
    intro no
    refine sinks (by omega) (by unfold Up; omega) (chain_set g (by omega) ?_ ?_ ?_ ?_)
    · intro m e z; omega
    · intro m e _; rw [show m = n-2 by omega]; exact no
    · intro _ z; omega
    · intro _ z; omega

/-- In a stuck pose the arrow of an off bar follows from the bars before it. -/
theorem chain_low {p : Fin k → Nat} (g : Chain k (nth p)) (st : Stuck (arrows k) (heads k) p)
    {m : Nat} (hm : m+2 < k) (off : ¬Up k (nth p) (m+2)) :
    nth p (m+2) = if nth p (m+1) + (2 - (m+1)) = 2 then 2 else if nth p m + (2 - m) = 2
      then 1 else 0 := by
  have top : nth p (m+2) ≤ 2 ∧ (nth p (m+2) = 2 → m+2+1 < k) := by
    have a := g.size (m+2) hm
    unfold Up at off
    clear g st
    omega
  have zero : nth p (m+2) + (2 - (m+2)) = nth p (m+2) := by
    rw [show 2 - (m+2) = 0 by omega]; rfl
  have d := chain_stuck g st hm
  rw [zero] at d
  have d1 : nth p (m+2) = 2 → nth p (m+1) + (2 - (m+1)) = 2 :=
    fun h => d.1 (Nat.le_add_left _ _) (top.2 h) h
  have d2 : nth p (m+2) = 1 → nth p m + (2 - m) = 2 := d.2 (Nat.le_add_left _ _)
  have b := g.near (m+1) hm
  rw [show m+1+1 = m+2 from rfl,zero] at b
  have c := g.next m hm
  have e := (chain_stuck g st (Nat.lt_of_succ_lt hm)).1 (Nat.le_add_left _ _) hm
  by_cases u : nth p (m+1) + (2 - (m+1)) = 2
  · have b := b u
    have c := c (e u)
    rw [if_pos u]
    clear d e d1 d2 u off st g zero
    omega
  · have n2 : nth p (m+2) ≠ 2 := fun h => u (d1 h)
    rw [if_neg u]
    by_cases v : nth p m + (2 - m) = 2
    · have c := c v
      rw [if_pos v]
      clear b d e d1 d2 u v off st g zero
      omega
    · have n1 : nth p (m+2) ≠ 1 := fun h => v (d2 h)
      rw [if_neg v]
      clear b c d e d1 d2 u v off st g zero
      omega

theorem chain_one {p q : Fin k → Nat} (gp : Chain k (nth p)) (gq : Chain k (nth q))
    (e : (heads k).read p = (heads k).read q) (sp : Stuck (arrows k) (heads k) p)
    (sq : Stuck (arrows k) (heads k) q) : p = q := by
  have up : ∀ {n}, n < k → (Up k (nth p) n ↔ Up k (nth q) n) := by
    intro n hn
    have x := heads_on (p := p) ⟨n,hn⟩
    have y := heads_on (p := q) ⟨n,hn⟩
    rw [congrFun e] at x
    exact x.symm.trans y
  have same : ∀ n, n < k → nth p n = nth q n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro hn
      have u := up hn
      by_cases on : Up k (nth p) n
      · have on' := u.mp on
        unfold Up at on on'
        omega
      have on' : ¬Up k (nth q) n := fun h => on (u.mpr h)
      match n with
      | 0 =>
        have a := gp.size 0 hn
        have b := gq.size 0 hn
        unfold Up at on on'
        omega
      | 1 =>
        have a := gp.size 1 hn
        have b := gq.size 1 hn
        have c := gp.near 0 hn
        have d := gq.near 0 hn
        have s := (chain_stuck gp sp hn).1 (by omega)
        have t := (chain_stuck gq sq hn).1 (by omega)
        have z := ih 0 (by omega) (by omega)
        rw [← z] at d t
        unfold Up at on on'
        simp only [Nat.zero_add,Nat.sub_self,Nat.sub_zero] at a b c d s t on on'
        omega
      | m+2 =>
        rw [chain_low gp sp hn on,chain_low gq sq hn on',ih (m+1) (by omega) (by omega),
          ih m (by omega) (by omega)]
  funext i
  have := same i.val i.isLt
  rwa [nth_fin,nth_fin] at this

/-! ## A pose for every setting, and every single change -/

/-- All entries before `n` are off. -/
def quiet (s : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => quiet s n && !s n

theorem quiet_off {s : Nat → Bool} : ∀ {n : Nat}, quiet s n = true → ∀ m, m < n → s m = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, q, m, h => by
    simp only [quiet,Bool.and_eq_true,Bool.not_eq_true'] at q
    by_cases e : m = n
    · rw [e]; exact q.2
    · exact quiet_off q.1 m (by omega)

/-- Bars before the first on bar show R and later off bars show L, except that bar `i` shows R
and the bar after it S. -/
def lay (k i : Nat) (s : Nat → Bool) (n : Nat) : Nat :=
  if s n = true then (if n+1 < k then 3 else 2) else if quiet s n = true then 2
  else if n = i ∧ n+1 < k then 2 else if n = i+1 then 0 else 1

/-- All that is used about `lay`. -/
theorem lay_cases (k i : Nat) (s : Nat → Bool) (n : Nat) :
    (s n = true ∧ n+1 < k ∧ lay k i s n = 3) ∨ (s n = true ∧ ¬n+1 < k ∧ lay k i s n = 2) ∨
    (s n = false ∧ quiet s n = true ∧ lay k i s n = 2) ∨
    (s n = false ∧ quiet s n = false ∧ n = i ∧ n+1 < k ∧ lay k i s n = 2) ∨
    (s n = false ∧ quiet s n = false ∧ n = i+1 ∧ lay k i s n = 0) ∨
    (s n = false ∧ quiet s n = false ∧ n ≠ i+1 ∧ (n = i → ¬n+1 < k) ∧ lay k i s n = 1) := by
  unfold lay
  cases s n with
  | true => by_cases h : n+1 < k <;> simp [h]
  | false => cases quiet s n with
    | true => simp
    | false =>
      by_cases h : n = i
      · by_cases g : n+1 < k
        · have g' : i+1 < k := h ▸ g
          simp [h,g']
        · have g' : ¬i+1 < k := h ▸ g
          simp [h,g']
      · by_cases g : n = i+1 <;> simp [h,g]

theorem lay_low {i : Nat} {s : Nat → Bool} (off : s i = false) (n : Nat) :
    2 - n ≤ lay k i s n := by
  have first : quiet s 0 = true := rfl
  have second : i = 0 → quiet s 1 = true := by
    intro e; subst e
    show (true && !s 0) = true
    rw [off]; rfl
  rcases lay_cases k i s n with c | c | c | c | c | c
  · omega
  · omega
  · omega
  · omega
  · by_cases h : i = 0
    · have a := c.2.1
      rw [c.2.2.1,h,second h] at a; cases a
    · omega
  · by_cases h : n = 0
    · have a := c.2.1
      rw [h,first] at a; cases a
    · omega

theorem lay_chain {i : Nat} {s : Nat → Bool} (off : s i = false) :
    Chain k (fun n => lay k i s n - (2 - n)) := by
  have low : ∀ n, lay k i s n - (2 - n) + (2 - n) = lay k i s n := fun n =>
    Nat.sub_add_cancel (lay_low off n)
  refine ⟨?_,?_,?_⟩
  · intro n _
    show lay k i s n - (2 - n) + (2 - n) ≤ 3 ∧ (_ → lay k i s n - (2 - n) + (2 - n) ≤ 2)
    rw [low]
    have := lay_cases k i s n
    omega
  · intro n hn
    show lay k i s n - (2 - n) + (2 - n) = 2 →
      lay k i s (n+1) - (2 - (n+1)) + (2 - (n+1)) ≠ 1
    rw [low,low]
    intro r l
    have q : quiet s (n+1) = (quiet s n && !s n) := rfl
    rcases lay_cases k i s n with c | c | c | c | c | c
    · omega
    · omega
    · rw [c.1,c.2.1] at q
      have := lay_cases k i s (n+1)
      rw [q] at this
      simp at this
      omega
    · have := lay_cases k i s (n+1)
      omega
    · omega
    · omega
  · intro n hn
    show lay k i s n - (2 - n) + (2 - n) = 2 → lay k i s (n+2) - (2 - (n+2)) ≠ 0
    rw [low,show 2 - (n+2) = 0 by omega,Nat.sub_zero]
    intro r z
    have q : quiet s (n+2) = ((quiet s n && !s n) && !s (n+1)) := rfl
    rcases lay_cases k i s n with c | c | c | c | c | c
    · omega
    · omega
    · rw [c.1,c.2.1] at q
      cases h : s (n+1) with
      | false =>
        rw [h] at q
        have := lay_cases k i s (n+2)
        rw [q] at this
        simp at this
        omega
      | true =>
        have ne : n+2 ≠ i+1 := by
          intro e
          rw [show n+1 = i by omega,off] at h
          cases h
        have := lay_cases k i s (n+2)
        omega
    · have := lay_cases k i s (n+2)
      omega
    · omega
    · omega

theorem lay_up {i : Nat} {s : Nat → Bool} (off : s i = false) (some : ∃ v, v < k ∧ s v = true)
    {n : Nat} (hn : n < k) : Up k (fun n => lay k i s n - (2 - n)) n ↔ s n = true := by
  have low : lay k i s n - (2 - n) + (2 - n) = lay k i s n := Nat.sub_add_cancel (lay_low off n)
  show ((_ ∧ lay k i s n - (2 - n) + (2 - n) = 3) ∨ (_ ∧ lay k i s n - (2 - n) + (2 - n) = 2)) ↔ _
  rw [low]
  have last : s n = false → quiet s n = true → n+1 < k := by
    intro a b
    obtain ⟨v,hv,on⟩ := some
    apply Classical.byContradiction
    intro no
    by_cases e : v = n
    · rw [e,a] at on; cases on
    · rw [quiet_off b v (by omega)] at on; cases on
  rcases lay_cases k i s n with c | c | c | c | c | c
  · simp only [c.1,iff_true]; omega
  · simp only [c.1,iff_true]; omega
  · have := last c.1 c.2.1
    simp only [c.1,Bool.false_eq_true,iff_false]; omega
  · simp only [c.1,Bool.false_eq_true,iff_false]; omega
  · simp only [c.1,Bool.false_eq_true,iff_false]; omega
  · simp only [c.1,Bool.false_eq_true,iff_false]; omega

/-- A setting as a sequence, off beyond the end. -/
def tail (s : Fin k → Bool) (n : Nat) : Bool := if h : n < k then s ⟨n,h⟩ else false

theorem tail_fin (s : Fin k → Bool) (v : Fin k) : tail s v.val = s v := dif_pos v.isLt

/-- The pose `lay` in the machine. -/
def laid (i : Nat) (s : Fin k → Bool) : Fin k → Nat := fun j => lay k i (tail s) j.val - (2 - j.val)

theorem laid_legal {i : Nat} {s : Fin k → Bool} (off : tail s i = false) :
    (arrows k).Legal (laid i s) := by
  have g := lay_chain (k := k) off
  have e : ∀ {n}, n < k → nth (laid i s) n = lay k i (tail s) n - (2 - n) :=
    fun h => nth_row (fun n => lay k i (tail s) n - (2 - n)) h
  rw [arrows_legal]
  refine ⟨fun n hn => ?_,fun n hn => ?_,fun n hn => ?_⟩
  · rw [e hn]; exact g.size n hn
  · rw [e (by omega),e hn]; exact g.near n hn
  · rw [e (by omega),e hn]; exact g.next n hn

theorem laid_read {i : Nat} {s : Fin k → Bool} (off : tail s i = false) (some : Some s) :
    (heads k).read (laid i s) = s := by
  obtain ⟨w,hw⟩ := some
  funext v
  apply Bool.eq_iff_iff.mpr
  rw [heads_on]
  have := lay_up (k := k) off ⟨w.val,w.isLt,by rw [tail_fin]; exact hw⟩ v.isLt
  rw [tail_fin] at this
  rw [← this]
  have e : nth (laid i s) v.val = lay k i (tail s) v.val - (2 - v.val) :=
    nth_row (fun n => lay k i (tail s) n - (2 - n)) v.isLt
  unfold Up
  rw [e]

/-- **The arrow chain.** For every k at least one, k bars without any hidden bar and with
contacts only between pairs are exactly the rule "at least one of the k bars is on". -/
theorem arrows_exact (pos : 0 < k) : Realizes (arrows k) (heads k) Some := by
  refine realizes ?_ ?_ ?_ ?_
  · intro p lp
    obtain ⟨n,hn,u⟩ := chain_sound pos (arrows_legal.mp lp)
    exact ⟨⟨n,hn⟩,(heads_on ⟨n,hn⟩).mpr u⟩
  · intro s some
    have off : tail s k = false := dif_neg (Nat.lt_irrefl k)
    exact ⟨laid k s,laid_legal off,laid_read off some⟩
  · exact joined_of_stuck (every k) mem_every fun p q lp lq e sp sq =>
      chain_one (arrows_legal.mp lp) (arrows_legal.mp lq) e sp sq
  · apply exits_up
    intro s t i hs _ f low
    have off : tail s i.val = false := (tail_fin s i).trans low
    have lp := laid_legal (k := k) off
    have read := laid_read off hs
    -- bar i stands one step below its top
    have here : laid i.val s i + 1 = (arrows k).top i := by
      have c := lay_cases k i.val (tail s) i.val
      have b := lay_low (k := k) off i.val
      have last : quiet (tail s) i.val = true → i.val+1 < k := by
        intro q
        obtain ⟨v,hv⟩ := hs
        apply Classical.byContradiction
        intro no
        by_cases e : v.val = i.val
        · rw [Fin.ext e,low] at hv; cases hv
        · have := quiet_off q v.val (by have := v.isLt; omega)
          rw [tail_fin,hv] at this; cases this
      show lay k i.val (tail s) i.val - (2 - i.val) + 1 = _
      simp only [arrows]
      rcases c with c | c | c | c | c | c
      · exact Bool.noConfusion (off.symm.trans c.1)
      · exact Bool.noConfusion (off.symm.trans c.1)
      · rw [if_pos (last c.2.1)]; omega
      · rw [if_pos c.2.2.2.1]; omega
      · omega
      · rw [if_neg (c.2.2.2.1 rfl)]; omega
    refine ⟨laid i.val s,put i ((arrows k).top i) (laid i.val s),lp,?_,read,?_,?_⟩
    · have g := arrows_legal.mp lp
      rw [arrows_legal,nth_put]
      have := i.isLt
      refine chain_set g ?_ ?_ ?_ ?_ ?_
      all_goals simp only [arrows]; split <;> omega
    · funext v
      by_cases e : v = i
      · subst e
        have : t v = true := by
          cases h : t v with
          | true => rfl
          | false => exact absurd (h.trans low.symm) f.1
        rw [this]
        show decide (put v _ _ v = _) = true
        rw [put_same]; exact decide_eq_true rfl
      · rw [f.2 v e,← congrFun read v]
        show decide (put i _ _ v = _) = decide (laid i.val s v = _)
        rw [put_other e]
    · have := put_slide (i := i) (a := laid i.val s i) (b := (arrows k).top i)
        (Or.inl here.symm) (laid i.val s)
      rwa [put_self] at this

/-! ## The number of positions -/

theorem total_append {I : Type} (p : I → Nat) (a b : List I) :
    total p (a ++ b) = total p a + total p b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons i a ih =>
    show p i + total p (a ++ b) = p i + total p a + total p b
    rw [ih]; omega

theorem total_every (p : Fin k → Nat) : total p (every k) = total (nth p) (List.range k) := by
  have : ∀ (l : List Nat) (h : ∀ n, n ∈ l → n < k), total p (l.pmap Fin.mk h) = total (nth p) l := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons n l ih =>
      intro h
      show p ⟨n,_⟩ + total p _ = nth p n + total (nth p) l
      rw [ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
      have : nth p n = p ⟨n,h n (List.mem_cons_self _ _)⟩ := dif_pos _
      rw [this]
  exact this _ _

/-- The chain of k bars has 4k-4 positions. -/
theorem arrows_positions (h : 2 ≤ k) :
    total (fun i => (arrows k).top i + 1) (every k) = 4*k-4 := by
  rw [total_every]
  have at' : ∀ {n}, n < k → nth (fun i : Fin k => (arrows k).top i + 1) n =
      (if n+1 < k then 3 - (2 - n) else 2 - (2 - n)) + 1 := fun hn => dif_pos hn
  have sum : ∀ n, n+2 < k → total (nth fun i : Fin k => (arrows k).top i + 1)
      (List.range (n+2)) = 4*n+5 := by
    intro n
    induction n with
    | zero =>
      intro hn
      show nth _ 0 + (nth _ 1 + 0) = 5
      rw [at' (by omega),at' (by omega),if_pos (by omega),if_pos (by omega)]
    | succ n ih =>
      intro hn
      rw [List.range_succ,total_append,ih (by omega)]
      show _ + (nth _ (n+2) + 0) = _
      rw [at' (by omega),if_pos (by omega)]
      omega
  by_cases two : k = 2
  · subst two; decide
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+2+1 := ⟨k-3,by omega⟩
    rw [List.range_succ,total_append,sum n (by omega)]
    show _ + (nth _ (n+2) + 0) = _
    rw [at' (by omega),if_neg (by omega)]
    omega

/-- No bar has more than four positions. -/
theorem arrows_short (i : Fin k) : (arrows k).top i ≤ 3 := by
  simp only [arrows]; split <;> omega

end

end PairGates
