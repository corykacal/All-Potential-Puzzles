import PairGates
/-!
Two rows of bars as a board on which a token moves along the edges of a graph.

* `board_distance`: the least number of changes between the readings of two different vertices is
  2n+2 where n is their distance. Four changes per edge are enough (`board_four`) and not needed.
* `facing_exact`: two exact machines side by side, with posts between their visible bars, are exact
  for both rules and all posts. `facing_board` makes a board from any machine for "at least one".
* `board_machine`, `board_price`: a board for every graph on m+3 vertices with 4m+6 bars.
* `graph_distance`: on an exact machine of a graph with stations and corridors the least number of
  crossings is twice the distance.
-/

namespace PairGates

universe u v w

section

/-! ## The adjacency board -/

variable {V : Type u} {G : V → V → Prop} {i j x y z : V} {n m k : Nat}
variable {s t : Bool × V → Bool}

/-- Two rows of bars, one bar per vertex in each row. In both rows some bar is on. A bar of the
first row and a bar of the second are on together only if their vertices are equal or adjacent. -/
def Board (G : V → V → Prop) (s : Bool × V → Bool) : Prop :=
  (∀ b, ∃ x, s (b,x) = true) ∧ ∀ x y, s (false,x) = true → s (true,y) = true → x = y ∨ G x y

/-- A walk with `n` edges in the graph. -/
inductive Hop (G : V → V → Prop) : V → V → Nat → Prop where
  | stay (x) : Hop G x x 0
  | step {x y z n} : G x y → Hop G y z n → Hop G x z (n+1)

theorem Hop.join (a : Hop G x y n) (b : Hop G y z m) : Hop G x z (n+m) := by
  induction a with
  | stay => rw [Nat.zero_add]; exact b
  | step e _ ih => rw [Nat.succ_add]; exact .step e (ih b)

theorem Hop.back (sym : ∀ x y, G x y → G y x) (a : Hop G x y n) : Hop G y x n := by
  induction a with
  | stay => exact .stay _
  | step e _ ih => exact ih.join (.step (sym _ _ e) (.stay _))

/-- Both orders of the two rows give the same test. -/
theorem board_near (sym : ∀ x y, G x y → G y x) (h : Board G s) {b : Bool}
    (hx : s (b,x) = true) (hy : s (!b,y) = true) : y = x ∨ G y x := by
  cases b with
  | false => exact (h.2 x y hx hy).elim (fun e => Or.inl e.symm) (fun e => Or.inr (sym _ _ e))
  | true => exact h.2 y x hy hx

/-- Every bar that is on in row `b` lies within `k` steps of `i`. -/
def Within (G : V → V → Prop) (i : V) (s : Bool × V → Bool) (b : Bool) (k : Nat) : Prop :=
  ∀ x, s (b,x) = true → ∃ n, n ≤ k ∧ Hop G i x n

/-- One row lies within `k` steps and the other within `k-1`. -/
def Level (G : V → V → Prop) (i : V) (s : Bool × V → Bool) (k : Nat) : Prop :=
  ∃ b, Within G i s b k ∧ Within G i s (!b) (k-1)

/-- Switching one bar on raises the level by at most one. -/
theorem level_add (sym : ∀ x y, G x y → G y x) (ok : Board G t) {b : Bool}
    (f : Flip (b,x) s t) (off : s (b,x) = false) (h : Level G i s k) : Level G i t (k+1) := by
  have all : ∀ c, Within G i s c k := by
    intro c
    obtain ⟨d,h1,h2⟩ := h
    by_cases e : c = d
    · rw [e]; exact h1
    · have : c = !d := by cases c <;> cases d <;> simp_all
      rw [this]
      intro x hx
      obtain ⟨n,le,a⟩ := h2 x hx
      exact ⟨n,by omega,a⟩
  have on : t (b,x) = true := by
    have := f.1
    rw [off] at this
    cases h : t (b,x) with
    | false => exact absurd h this
    | true => rfl
  have other : ∀ c y, (c,y) ≠ (b,x) → t (c,y) = true → ∃ n, n ≤ k ∧ Hop G i y n := by
    intro c y ne hy
    rw [f.2 _ ne] at hy
    exact all c y hy
  refine ⟨b,?_,?_⟩
  · intro y hy
    by_cases e : y = x
    · subst e
      obtain ⟨z,hz⟩ := ok.1 (!b)
      obtain ⟨n,le,a⟩ := other (!b) z (fun e => by cases b <;> cases congrArg Prod.fst e) hz
      rcases board_near sym ok on hz with e | e
      · subst e; exact ⟨n,by omega,a⟩
      · exact ⟨n+1,by omega,a.join (.step e (.stay _))⟩
    · obtain ⟨n,le,a⟩ := other b y (fun h => e (congrArg Prod.snd h)) hy
      exact ⟨n,by omega,a⟩
  · intro y hy
    exact other (!b) y (fun e => by cases b <;> cases congrArg Prod.fst e) hy

/-- Switching a bar off does not raise the level. -/
theorem level_sub {b : Bool} (f : Flip (b,x) s t) (on : s (b,x) = true) (h : Level G i s k) :
    Level G i t k := by
  have sub : ∀ v, t v = true → s v = true := by
    intro v hv
    by_cases e : v = (b,x)
    · rw [e]; exact on
    · rwa [f.2 v e] at hv
  obtain ⟨c,h1,h2⟩ := h
  exact ⟨c,fun y hy => h1 y (sub _ hy),fun y hy => h2 y (sub _ hy)⟩

/-- A play of length a+d with a switches on and d switches off raises every forward level by
at most a and every backward level by at most d. -/
theorem levels (sym : ∀ x y, G x y → G y x) {w : List (Bool × V)}
    (h : Walk (bits (Board G)) s w t) : ∃ a d, a+d = w.length ∧
      (∀ i k, Level G i s k → Level G i t (k+a)) ∧
      (∀ j k, Level G j t k → Level G j s (k+d)) := by
  induction h with
  | stay => exact ⟨0,0,rfl,fun _ _ h => h,fun _ _ h => h⟩
  | @move s r t l w c _ ih =>
    obtain ⟨a,d,len,fw,bw⟩ := ih
    obtain ⟨as,ar,f⟩ := c
    obtain ⟨b,x⟩ := l
    cases off : s (b,x) with
    | false =>
      refine ⟨a+1,d,by rw [List.length_cons]; omega,?_,?_⟩
      · intro i k h
        have := fw i (k+1) (level_add sym ar f off h)
        rwa [show k+1+a = k+(a+1) by omega] at this
      · intro j k h
        have on : r (b,x) = true := by
          have := f.1
          rw [off] at this
          cases h : r (b,x) with
          | false => exact absurd h this
          | true => rfl
        exact level_sub f.back on (bw j k h)
    | true =>
      refine ⟨a,d+1,by rw [List.length_cons]; omega,?_,?_⟩
      · intro i k h
        exact fw i k (level_sub f off h)
      · intro j k h
        have low : r (b,x) = false := by
          have := f.1
          rw [off] at this
          cases h : r (b,x) with
          | false => rfl
          | true => exact absurd h this
        exact level_add sym as f.back low (bw j k h)

variable [DecidableEq V]

/-- Row `b` shows only `x` and the other row only `y`. -/
def ends (b : Bool) (x y : V) : Bool × V → Bool :=
  fun l => if l.1 = b then decide (l.2 = x) else decide (l.2 = y)

/-- Both rows show only `i`. -/
def diag (i : V) : Bool × V → Bool := fun l => decide (l.2 = i)

theorem level_diag (i : V) : Level G i (diag i) 0 := by
  have : ∀ b, Within G i (diag i) b 0 := by
    intro b x hx
    have : x = i := of_decide_eq_true hx
    subst this
    exact ⟨0,Nat.le_refl _,.stay _⟩
  exact ⟨false,this _,this _⟩

theorem level_end (ne : i ≠ j) (h : Level G i (diag j) k) : ∃ n, n+1 ≤ k ∧ Hop G i j n := by
  obtain ⟨b,_,h⟩ := h
  obtain ⟨n,le,a⟩ := h j (decide_eq_true rfl)
  cases a with
  | stay => exact absurd rfl ne
  | @step _ y _ n e a => exact ⟨n+1,by omega,.step e a⟩

/-- **Lower bound.** A play between two different vertices costs at least two changes more
than twice the number of edges of some walk. -/
theorem board_lower (sym : ∀ x y, G x y → G y x) {w : List (Bool × V)} (ne : i ≠ j)
    (h : Walk (bits (Board G)) (diag i) w (diag j)) : ∃ n, Hop G i j n ∧ 2*n+2 ≤ w.length := by
  obtain ⟨a,d,len,fw,bw⟩ := levels sym h
  obtain ⟨n,hn,p⟩ := level_end ne (fw i 0 (level_diag i))
  obtain ⟨m,hm,q⟩ := level_end (Ne.symm ne) (bw j 0 (level_diag j))
  by_cases le : n ≤ m
  · exact ⟨n,p,by omega⟩
  · exact ⟨m,q.back sym,by omega⟩

theorem ends_flip (b : Bool) (x y : V) : ends b x y = ends (!b) y x := by
  funext l
  obtain ⟨c,z⟩ := l
  show (if c = b then _ else _) = if c = !b then _ else _
  cases b <;> cases c <;> rfl

theorem ends_diag (b : Bool) (x : V) : ends b x x = diag x := by
  funext l
  show (if _ then _ else _) = _
  split <;> rfl

/-- One row may move between two vertices near the vertex shown by the other row. -/
theorem leap (sym : ∀ x y, G x y → G y x) (b : Bool) (hx : x = y ∨ G x y) (hz : z = y ∨ G z y) :
    ∃ w, Walk (bits (Board G)) (ends b x y) w (ends b z y) ∧ w.length ≤ 2 := by
  by_cases e : x = z
  · subst e; exact ⟨[],.stay _,Nat.zero_le _⟩
  let both : Bool × V → Bool :=
    fun l => if l.1 = b then decide (l.2 = x ∨ l.2 = z) else decide (l.2 = y)
  have near : ∀ s : Bool × V → Bool, (∃ v, s (b,v) = true) →
      (∀ v, s (b,v) = true → v = x ∨ v = z) → (∀ v, s (!b,v) = true ↔ v = y) → Board G s := by
    intro s some own other
    have key : ∀ v w, s (b,v) = true → s (!b,w) = true → v = w ∨ G v w := by
      intro v w hv hw
      rw [(other w).mp hw]
      rcases own v hv with e | e
      · rw [e]; exact hx
      · rw [e]; exact hz
    constructor
    · intro c
      by_cases e : c = b
      · rw [e]; exact some
      · have : c = !b := by cases b <;> cases c <;> simp_all
        rw [this]; exact ⟨y,(other y).mpr rfl⟩
    · intro v w hv hw
      cases b with
      | false => exact key v w hv hw
      | true =>
        exact (key w v hw hv).elim (fun e => Or.inl e.symm) (fun e => Or.inr (sym _ _ e))
  have b1 : Board G (ends b x y) := near _ ⟨x,by simp [ends]⟩
    (fun v h => by simp [ends] at h; exact Or.inl h) (fun v => by simp [ends])
  have b2 : Board G both := near _ ⟨x,by simp [both]⟩
    (fun v h => by simpa [both] using h) (fun v => by simp [both])
  have b3 : Board G (ends b z y) := near _ ⟨z,by simp [ends]⟩
    (fun v h => by simp [ends] at h; exact Or.inr h) (fun v => by simp [ends])
  have f1 : Flip (b,z) (ends b x y) both := by
    refine ⟨by simp [ends,both,Ne.symm e],?_⟩
    intro l ne
    obtain ⟨c,v⟩ := l
    show (if c = b then decide (v = x ∨ v = z) else _) = if c = b then decide (v = x) else _
    split
    · next h =>
      have : v ≠ z := fun k => ne (by rw [h,k])
      simp [this]
    · rfl
  have f2 : Flip (b,x) both (ends b z y) := by
    refine ⟨by simp [ends,both,e],?_⟩
    intro l ne
    obtain ⟨c,v⟩ := l
    show (if c = b then decide (v = z) else _) = if c = b then decide (v = x ∨ v = z) else _
    split
    · next h =>
      have : v ≠ x := fun k => ne (by rw [h,k])
      simp [this]
    · rfl
  exact ⟨[(b,z),(b,x)],.move ⟨b1,b2,f1⟩ (.move ⟨b2,b3,f2⟩ (.stay _)),Nat.le_refl _⟩

/-- One row runs ahead of the other. -/
theorem relay_race (sym : ∀ x y, G x y → G y x) (h : Hop G y j n) :
    ∀ b x, x = y ∨ G x y →
      ∃ w, Walk (bits (Board G)) (ends b x y) w (diag j) ∧ w.length ≤ 2*n+2 := by
  induction h with
  | stay y =>
    intro b x hx
    obtain ⟨w,a,le⟩ := leap sym b hx (Or.inl rfl : y = y ∨ G y y)
    rw [ends_diag] at a
    exact ⟨w,a,le⟩
  | @step y v j n e _ ih =>
    intro b x hx
    obtain ⟨w,a,le⟩ := leap sym b hx (Or.inr (sym _ _ e) : v = y ∨ G v y)
    rw [ends_flip b v y] at a
    obtain ⟨w',a',le'⟩ := ih (!b) y (Or.inr e)
    exact ⟨w ++ w',a.join a',by rw [List.length_append]; omega⟩

/-- **Upper bound.** A walk with n edges costs at most 2n+2 changes. -/
theorem board_upper (sym : ∀ x y, G x y → G y x) (h : Hop G i j n) :
    ∃ w, Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length ≤ 2*n+2 := by
  have := relay_race sym h false i (Or.inl rfl)
  rwa [ends_diag] at this

/-- Returning to equal rows after every edge costs at most four changes per edge. -/
theorem board_four (sym : ∀ x y, G x y → G y x) (h : Hop G i j n) :
    ∃ w, Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length ≤ 4*n := by
  induction h with
  | stay => exact ⟨[],.stay _,Nat.zero_le _⟩
  | step e _ ih =>
    obtain ⟨w,a,le⟩ := ih
    obtain ⟨w',a',le'⟩ := board_upper sym (.step e (.stay _))
    exact ⟨w' ++ w,a'.join a,by rw [List.length_append]; omega⟩

/-- The board connects two vertices exactly when the graph does. -/
theorem board_connected (sym : ∀ x y, G x y → G y x) (i j : V) :
    (∃ w, Walk (bits (Board G)) (diag i) w (diag j)) ↔ ∃ n, Hop G i j n := by
  constructor
  · intro ⟨w,h⟩
    by_cases e : i = j
    · subst e; exact ⟨0,.stay _⟩
    · obtain ⟨n,a,_⟩ := board_lower sym e h; exact ⟨n,a⟩
  · intro ⟨n,h⟩
    obtain ⟨w,a,_⟩ := board_upper sym h
    exact ⟨w,a⟩

/-- **The exact price.** Between two different vertices at distance n the least number of
changes is 2n+2. -/
theorem board_distance (sym : ∀ x y, G x y → G y x) (ne : i ≠ j) (N : Nat) :
    Least (fun k => ∃ w, Walk (bits (Board G)) (diag i) w (diag j) ∧ w.length = k) N ↔
      ∃ n, Least (Hop G i j) n ∧ N = 2*n+2 := by
  constructor
  · intro ⟨⟨w,a,len⟩,low⟩
    obtain ⟨n,h,le⟩ := board_lower sym ne a
    have up : ∀ m, Hop G i j m → N ≤ 2*m+2 := by
      intro m hm
      obtain ⟨w',a',le'⟩ := board_upper sym hm
      exact Nat.le_trans (low _ ⟨w',a',rfl⟩) le'
    have := up n h
    refine ⟨n,⟨h,?_⟩,by omega⟩
    intro m hm
    have := up m hm
    omega
  · intro ⟨n,⟨h,low⟩,e⟩
    subst e
    have bound : ∀ w, Walk (bits (Board G)) (diag i) w (diag j) → 2*n+2 ≤ w.length := by
      intro w a
      obtain ⟨m,hm,le⟩ := board_lower sym ne a
      have := low m hm
      omega
    constructor
    · obtain ⟨w,a,le⟩ := board_upper sym h
      exact ⟨w,a,Nat.le_antisymm le (bound w a)⟩
    · intro k ⟨w,a,len⟩
      rw [← len]; exact bound w a

end

section

/-! ## Two machines facing each other, with posts between their inputs -/

variable {I : Type u} {V : Type v} {M : Bool → Machine I} {d : View V I} {post : V → V → Prop}
variable {p q : Bool × I → Nat} {A : Bool → (V → Bool) → Prop}

/-- The machines `M false` and `M true` side by side. A post for `(v,w)` stops input `v` of the
first from being on together with input `w` of the second. -/
def facing (M : Bool → Machine I) (d : View V I) (post : V → V → Prop) : Machine (Bool × I) where
  top l := (M l.1).top l.2
  ok l k a b := (l.1 = k.1 → (M l.1).ok l.2 k.2 a b) ∧
    (l.1 = false → k.1 = true → ∀ v w, d.bar v = l.2 → d.bar w = k.2 → post v w →
      ¬(d.on v a = true ∧ d.on w b = true))

/-- The player watches both sets of inputs. -/
def double (d : View V I) : View (Bool × V) (Bool × I) where
  bar l := (l.1,d.bar l.2)
  on l := d.on l.2
  apart l k h := by
    have h : (l.1,d.bar l.2) = (k.1,d.bar k.2) := h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    exact Prod.ext a (d.apart _ _ b)

theorem facing_legal : (facing M d post).Legal p ↔
    (∀ b, (M b).Legal fun i => p (b,i)) ∧ ∀ v w, post v w →
      ¬((double d).read p (false,v) = true ∧ (double d).read p (true,w) = true) := by
  constructor
  · intro h
    refine ⟨fun b => ⟨fun i => h.low (b,i),fun i j ne => ?_⟩,?_⟩
    · exact (h.fit (b,i) (b,j) (fun e => ne (congrArg Prod.snd e))).1 rfl
    · intro v w x
      exact (h.fit (false,d.bar v) (true,d.bar w) (fun e => by cases congrArg Prod.fst e)).2
        rfl rfl v w rfl rfl x
  · intro ⟨h,x⟩
    constructor
    · intro l; exact (h l.1).low l.2
    · intro l k ne
      constructor
      · intro e
        obtain ⟨b,i⟩ := l
        obtain ⟨c,j⟩ := k
        have e : b = c := e
        subst e
        exact (h b).fit i j (fun e => ne (congrArg _ e))
      · intro lf kt v w hv hw y
        obtain ⟨b,i⟩ := l
        obtain ⟨c,j⟩ := k
        have lf : b = false := lf
        have kt : c = true := kt
        have hv : d.bar v = i := hv
        have hw : d.bar w = j := hw
        subst lf; subst kt; subst hv; subst hw
        exact x v w y

/-- Row `b` at `r` and the other row as in `p`. -/
def splice (b : Bool) (r : I → Nat) (p : Bool × I → Nat) : Bool × I → Nat :=
  fun l => if l.1 = b then r l.2 else p l

theorem splice_same (b : Bool) (r : I → Nat) (p : Bool × I → Nat) :
    (fun i => splice b r p (b,i)) = r := by funext i; exact if_pos rfl

theorem splice_other {b c : Bool} (h : c ≠ b) (r : I → Nat) (p : Bool × I → Nat) :
    (fun i => splice b r p (c,i)) = fun i => p (c,i) := by funext i; exact if_neg h

theorem double_read (p : Bool × I → Nat) (b : Bool) (v : V) :
    (double d).read p (b,v) = d.read (fun i => p (b,i)) v := rfl

theorem splice_read {b : Bool} {r : I → Nat} (e : d.read r = d.read fun i => p (b,i)) :
    (double d).read (splice b r p) = (double d).read p := by
  funext l
  obtain ⟨c,v⟩ := l
  rw [double_read,double_read]
  by_cases h : c = b
  · subst h; rw [splice_same,e]
  · rw [splice_other h]

theorem splice_legal {b : Bool} {r : I → Nat} (lp : (facing M d post).Legal p)
    (lr : (M b).Legal r) (e : d.read r = d.read fun i => p (b,i)) :
    (facing M d post).Legal (splice b r p) := by
  rw [facing_legal] at lp ⊢
  refine ⟨?_,?_⟩
  · intro c
    by_cases h : c = b
    · subst h; rw [splice_same]; exact lr
    · rw [splice_other h]; exact lp.1 c
  · rw [splice_read e]; exact lp.2

/-- Silent play of one side is silent play of the whole. -/
theorem splice_drift {b : Bool} {r r' : I → Nat} (lp : (facing M d post).Legal p)
    (h : Drift ((M b).play d) r r') : d.read r = (d.read fun i => p (b,i)) →
    Drift ((facing M d post).play (double d)) (splice b r p) (splice b r' p) := by
  induction h with
  | stop => intro _; exact .stop _
  | @step x y z s _ ih =>
    intro e
    obtain ⟨lx,ly,⟨i,m⟩,k⟩ := s
    have e' := k.symm.trans e
    refine .step ⟨splice_legal lp lx e,splice_legal lp ly e',⟨(b,i),?_,?_⟩,?_⟩ (ih e')
    · show (if b = b then y i else _) = (if b = b then x i else _) + 1 ∨
        (if b = b then x i else _) = (if b = b then y i else _) + 1
      rw [if_pos rfl,if_pos rfl]; exact m.one
    · intro l ne
      show (if l.1 = b then y l.2 else _) = if l.1 = b then x l.2 else _
      split
      · next h => exact m.rest _ (fun e => ne (Prod.ext h e))
      · rfl
    · rw [splice_read e,splice_read e']

/-- **Side by side.** If both machines are exact then together with the posts they are exactly
the two rules and the forbidden pairs. -/
theorem facing_exact (h : ∀ b, Realizes (M b) d (A b)) :
    Realizes (facing M d post) (double d) (fun s => (∀ b, A b fun v => s (b,v)) ∧
      ∀ v w, post v w → ¬(s (false,v) = true ∧ s (true,w) = true)) := by
  apply realizes
  · intro p lp
    rw [facing_legal] at lp
    exact ⟨fun b => (h b).sound (lp.1 b),lp.2⟩
  · intro s ⟨a,x⟩
    have some : ∀ b, ∃ r, (M b).Legal r ∧ d.read r = fun v => s (b,v) := fun b => (h b).full (a b)
    obtain ⟨r0,l0,e0⟩ := some false
    obtain ⟨r1,l1,e1⟩ := some true
    let p : Bool × I → Nat := fun l => match l with
      | (false,i) => r0 i
      | (true,i) => r1 i
    have rd : (double d).read p = s := by
      funext l
      obtain ⟨b,v⟩ := l
      cases b
      · exact congrFun e0 v
      · exact congrFun e1 v
    refine ⟨p,?_,rd⟩
    rw [facing_legal,rd]
    exact ⟨fun b => by cases b; exact l0; exact l1,x⟩
  · intro p q lp lq e
    have fp := facing_legal.mp lp
    have fq := facing_legal.mp lq
    have same : ∀ b, d.read (fun i => q (b,i)) = d.read fun i => p (b,i) := fun b =>
      funext fun v => (congrFun e (b,v)).symm
    have one := splice_drift lp ((h false).joined (fp.1 false) (fq.1 false) (same false).symm) rfl
    have lm := splice_legal (b := false) lp (fq.1 false) (same false)
    have part : (fun i => splice false (fun i => q (false,i)) p (true,i)) = fun i => p (true,i) :=
      splice_other (by decide) _ _
    have two := splice_drift (b := true) lm
      ((h true).joined (fp.1 true) (fq.1 true) (same true).symm) (by rw [part])
    have start : splice false (fun i => p (false,i)) p = p := by
      funext l
      obtain ⟨b,i⟩ := l
      cases b <;> rfl
    have mid : splice true (fun i => p (true,i)) (splice false (fun i => q (false,i)) p) =
        splice false (fun i => q (false,i)) p := by
      funext l
      obtain ⟨b,i⟩ := l
      cases b <;> rfl
    have stop : splice true (fun i => q (true,i)) (splice false (fun i => q (false,i)) p) = q := by
      funext l
      obtain ⟨b,i⟩ := l
      cases b <;> rfl
    rw [start] at one
    rw [mid,stop] at two
    exact one.join two
  · intro s t l as at' f
    obtain ⟨b,v⟩ := l
    have fb : Flip v (fun v => s (b,v)) (fun v => t (b,v)) :=
      ⟨f.1,fun w ne => f.2 (b,w) (fun e => ne (congrArg Prod.snd e))⟩
    obtain ⟨x,y,lx,ly,hx,hy,m⟩ := (h b).cross (as.1 b) (at'.1 b) fb
    obtain ⟨z,lz,hz⟩ := (h (!b)).full (as.1 (!b))
    have rest : ∀ v, t (!b,v) = s (!b,v) := fun v =>
      f.2 _ (fun e => by cases b <;> cases congrArg Prod.fst e)
    let whole : (I → Nat) → Bool × I → Nat := fun r l => if l.1 = b then r l.2 else z l.2
    have rb : ∀ r, (fun i => whole r (b,i)) = r := fun r => funext fun i => if_pos rfl
    have ro : ∀ r c, c ≠ b → (fun i => whole r (c,i)) = z := fun r c ne =>
      funext fun i => if_neg ne
    have flip : ∀ c, c ≠ b → c = !b := by intro c; cases c <;> cases b <;> decide
    have read : ∀ r (u : Bool × V → Bool), (d.read r = fun v => u (b,v)) → (∀ v, u (!b,v) = s (!b,v)) →
        (double d).read (whole r) = u := by
      intro r u hr hu
      funext l
      obtain ⟨c,v⟩ := l
      rw [double_read]
      by_cases e : c = b
      · subst e; rw [rb]; exact congrFun hr v
      · rw [ro r c e,hz,flip c e]; exact (hu v).symm
    have legal : ∀ r (u : Bool × V → Bool), (M b).Legal r → (d.read r = fun v => u (b,v)) →
        (∀ v, u (!b,v) = s (!b,v)) →
        (∀ v w, post v w → ¬(u (false,v) = true ∧ u (true,w) = true)) →
        (facing M d post).Legal (whole r) := by
      intro r u lr hr hu hp
      rw [facing_legal,read r u hr hu]
      refine ⟨?_,hp⟩
      intro c
      by_cases e : c = b
      · subst e; rw [rb]; exact lr
      · rw [ro r c e,flip c e]; exact lz
    refine ⟨whole x,whole y,legal x s lx hx (fun _ => rfl) as.2,legal y t ly hy rest at'.2,
      read x s hx (fun _ => rfl),read y t hy rest,?_,?_⟩
    · show (if b = b then y (d.bar v) else _) = (if b = b then x (d.bar v) else _) + 1 ∨
        (if b = b then x (d.bar v) else _) = (if b = b then y (d.bar v) else _) + 1
      rw [if_pos rfl,if_pos rfl]; exact m.one
    · intro l ne
      show (if l.1 = b then y l.2 else _) = if l.1 = b then x l.2 else _
      split
      · next h => exact m.rest _ (fun e => ne (Prod.ext h e))
      · rfl

end

section

/-! ## The board as a machine -/

/-- Two machines for "at least one is on", facing each other with a post at every pair of
different vertices without an edge, are exactly the adjacency board. -/
theorem facing_board {I : Type u} {V : Type v} {M : Bool → Machine I} {d : View V I}
    {G : V → V → Prop} (h : ∀ b, Realizes (M b) d Some) :
    Realizes (facing M d fun v w => ¬(v = w ∨ G v w)) (double d) (Board G) := by
  have h := facing_exact (post := fun v w => ¬(v = w ∨ G v w)) h
  have e : (fun s : Bool × V → Bool => (∀ b, Some fun v => s (b,v)) ∧
      ∀ v w, ¬(v = w ∨ G v w) → ¬(s (false,v) = true ∧ s (true,w) = true)) = Board G := by
    funext s
    apply propext
    refine and_congr_right fun _ => ?_
    constructor
    · intro h x y hx hy
      exact Classical.byContradiction fun n => h x y n ⟨hx,hy⟩
    · intro h x y n ⟨hx,hy⟩
      exact n (h x y hx hy)
  rw [e] at h
  exact h

/-- The adjacency board of a graph on m+3 vertices. Each side is a row of 2m+3 bars that shows
at least one vertex. A post at every pair of different vertices without an edge keeps the two
bars from being on together. -/
def boardMachine (m : Nat) (G : Fin (m+3) → Fin (m+3) → Prop) : Machine (Bool × Fin (2*m+3)) :=
  facing (fun _ => relay m) (inputs m) fun v w => ¬(v = w ∨ G v w)

theorem board_machine (m : Nat) (G : Fin (m+3) → Fin (m+3) → Prop) :
    Realizes (boardMachine m G) (double (inputs m)) (Board G) :=
  facing_board fun _ => relay_exact m

variable {m : Nat} {G : Fin (m+3) → Fin (m+3) → Prop} {i j : Fin (m+3)}
variable {p q : Bool × Fin (2*m+3) → Nat}

/-- The machine connects any pose over i with any pose over j exactly when the graph does. -/
theorem board_reach (sym : ∀ x y, G x y → G y x) (lp : (boardMachine m G).Legal p)
    (lq : (boardMachine m G).Legal q) (hp : (double (inputs m)).read p = diag i)
    (hq : (double (inputs m)).read q = diag j) :
    Steps (boardMachine m G) p q ↔ ∃ n, Hop G i j n := by
  rw [steps_play (double (inputs m)),(board_machine m G).reach lp lq,hp,hq]
  exact board_connected sym i j

/-- Between any two poses over different vertices at distance n the least number of visible
changes is 2n+2. -/
theorem board_price (sym : ∀ x y, G x y → G y x) (lp : (boardMachine m G).Legal p)
    (lq : (boardMachine m G).Legal q) (hp : (double (inputs m)).read p = diag i)
    (hq : (double (inputs m)).read q = diag j) (ne : i ≠ j) (N : Nat) :
    Least (fun k => ∃ w, Play ((boardMachine m G).play (double (inputs m))) p w q ∧
      w.length = k) N ↔ ∃ n, Least (Hop G i j) n ∧ N = 2*n+2 := by
  rw [(board_machine m G).distance lp lq N,hp,hq]
  exact board_distance sym ne N

/-! ## Stations and corridors of a graph -/

/-- The reading of a machine for a graph with edges E. A pose is at a station or in a corridor.
Edge e has the ends `tip e false` and `tip e true`, which may be equal. A label names the end of
the corridor at which the player enters or leaves. -/
def trip {V : Type u} {E : Type v} (tip : E → Bool → V) : Rule (V ⊕ E) (E × Bool) where
  allowed _ := True
  change s l t := (s = .inl (tip l.1 l.2) ∧ t = .inr l.1) ∨ (s = .inr l.1 ∧ t = .inl (tip l.1 l.2))

/-- A walk in the graph through n edges. -/
inductive Ride {V : Type u} {E : Type v} (tip : E → Bool → V) : V → V → Nat → Prop where
  | stay (v) : Ride tip v v 0
  | through {w n} (e b) : Ride tip (tip e (!b)) w n → Ride tip (tip e b) w (n+1)

variable {V : Type u} {E : Type v} {tip : E → Bool → V} {a b : V}

theorem trip_lift {n : Nat} (h : Ride tip a b n) :
    ∃ x, Walk (trip tip) (.inl a) x (.inl b) ∧ x.length = 2*n := by
  induction h with
  | stay => exact ⟨[],.stay _,rfl⟩
  | through e c _ ih =>
    obtain ⟨x,k,len⟩ := ih
    refine ⟨(e,c) :: (e,!c) :: x,.move (Or.inl ⟨rfl,rfl⟩) (.move (Or.inr ⟨rfl,rfl⟩) k),?_⟩
    simp only [List.length_cons]; omega

theorem trip_project {s t : V ⊕ E} {x : List (E × Bool)} (h : Walk (trip tip) s x t) :
    t = .inl b → (∀ a, s = .inl a → ∃ n, Ride tip a b n ∧ 2*n ≤ x.length) ∧
      (∀ e, s = .inr e → ∃ c n, Ride tip (tip e c) b n ∧ 2*n+1 ≤ x.length) := by
  induction h with
  | stay s =>
    intro e
    refine ⟨fun a h => ⟨0,?_,Nat.zero_le _⟩,fun f h => ?_⟩
    · rw [e] at h; cases h; exact .stay _
    · rw [e] at h; cases h
  | @move s r t l x c _ ih =>
    intro e
    obtain ⟨one,two⟩ := ih e
    obtain ⟨f,d⟩ := l
    rcases c with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · refine ⟨fun a h => ?_,fun g h => (by rw [h1] at h; cases h)⟩
      rw [h1] at h
      cases h
      obtain ⟨c,n,k,le⟩ := two f h2
      by_cases same : c = d
      · subst same
        exact ⟨n,k,by rw [List.length_cons]; omega⟩
      · have : c = !d := by cases c <;> cases d <;> simp_all
        subst this
        exact ⟨n+1,.through f d k,by rw [List.length_cons]; omega⟩
    · refine ⟨fun a h => (by rw [h1] at h; cases h),fun g h => ?_⟩
      rw [h1] at h
      cases h
      obtain ⟨n,k,le⟩ := one _ h2
      exact ⟨d,n,k,by rw [List.length_cons]; omega⟩

/-- **Machines for graphs.** If the stations and corridors of a machine are connected and every
corridor can be entered and left at its ends, then from every pose at station a to every pose at
station b the least number of crossings between stations and corridors is twice the distance in
the graph. Loops and parallel edges are allowed. -/
theorem graph_distance {P : Type w} {A : System P (E × Bool)} {read : P → V ⊕ E}
    (h : Exact A (trip tip) read) {p q : P} (lp : A.legal p) (lq : A.legal q)
    (hp : read p = .inl a) (hq : read q = .inl b) (N : Nat) :
    Least (fun k => ∃ x, Play A p x q ∧ x.length = k) N ↔
      ∃ n, Least (Ride tip a b) n ∧ N = 2*n := by
  rw [h.distance lp lq N,hp,hq]
  constructor
  · intro ⟨⟨x,k,len⟩,low⟩
    obtain ⟨n,r,le⟩ := (trip_project k rfl).1 a rfl
    have up : ∀ m, Ride tip a b m → N ≤ 2*m := by
      intro m hm
      obtain ⟨y,k',len'⟩ := trip_lift hm
      rw [← len']; exact low _ ⟨y,k',rfl⟩
    have := up n r
    exact ⟨n,⟨r,fun m hm => by have := up m hm; omega⟩,by omega⟩
  · intro ⟨n,⟨r,low⟩,e⟩
    subst e
    refine ⟨trip_lift r,?_⟩
    intro k ⟨x,w,len⟩
    obtain ⟨m,hm,le⟩ := (trip_project w rfl).1 a rfl
    have := low m hm
    omega

end

end PairGates
