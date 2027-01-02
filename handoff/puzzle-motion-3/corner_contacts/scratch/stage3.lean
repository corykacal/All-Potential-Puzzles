-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
/-!
Corner contacts. A puzzle of straight bars is easy exactly when its contacts are corners.

The bars, legal poses and steps are those of PairGates.lean. A contact is a corner if it forbids
exactly the poses in which one bar is at or beyond a position and another bar is at or beyond a
position. Beyond means higher or lower, for each bar separately.

* `median_legal`: with corner contacts the median of three legal poses, bar by bar, is legal.
* `shortest_play`: a goal that can be reached needs exactly the sum of the distances of the bars.
* `helpful_is_safe`, `stuck_means_never`, `solve`: greedy play never fails, as a procedure that
  returns a play or a proof that there is none.
* `corner_cut`, `corners_of_closed`: a set of poses that is closed under medians and joined by
  single steps is the set of legal poses of a machine with corner contacts.
* `ends_are_corners`, `two_places_corners`: contacts between ends of tracks are corners.
* `median_graph`: the poses and steps form a median graph.
* `greedy_iff_corners`: for every machine with pair rules, greedy play never gets stuck among the
  poses that can be reached from a start exactly when these are the legal poses of a machine with
  corner contacts.
* `one_stud_traps`: two bars with two and three positions and a single stud defeat greedy play.

See research/bars/three_positions.md.
-/

namespace CornerContacts

open PairGates

universe u

section

variable {I : Type u} {A : (I → Nat) → Prop} {M : Machine I}
variable {p q r s t : I → Nat} {i j : I} {n : Nat} {bars : List I}

/-! ## Distances, medians and plays -/

/-- The distance of two positions on one track. -/
def gap (a b : Nat) : Nat := (a - b) + (b - a)

/-- The middle one of three positions. -/
def mid (a b c : Nat) : Nat := max (min a b) (min (max a b) c)

/-- Position `x` lies between `a` and `b`, ends included. -/
def Btw (a x b : Nat) : Prop := (a ≤ x ∧ x ≤ b) ∨ (b ≤ x ∧ x ≤ a)

theorem mid_cases (a b c : Nat) : (mid a b c = a ∧ Btw b a c) ∨ (mid a b c = b ∧ Btw a b c) ∨
    (mid a b c = c ∧ Btw a c b) := by
  unfold mid Btw; omega

/-- The middle position moves by at most one when one of the three moves by one. -/
theorem mid_step {a a' b c : Nat} (h : a' = a+1 ∨ a = a'+1) : mid a' b c = mid a b c ∨
    mid a' b c = mid a b c + 1 ∨ mid a b c = mid a' b c + 1 := by
  unfold mid; omega

/-- Every bar takes the middle one of its three positions. -/
def median (p q r : I → Nat) : I → Nat := fun i => mid (p i) (q i) (r i)

/-- The sum of the distances of the bars in the list. -/
def dist (p q : I → Nat) (bars : List I) : Nat := total (fun i => gap (p i) (q i)) bars

/-- `Run A p n q` is a play of exactly `n` single steps from `p` to `q` through poses of `A`. -/
inductive Run (A : (I → Nat) → Prop) : (I → Nat) → Nat → (I → Nat) → Prop where
  | stop {p} : A p → Run A p 0 p
  | step {p q r i n} : A p → Slide i p q → Run A q n r → Run A p (n+1) r

theorem Run.first (a : Run A p n q) : A p := by cases a <;> assumption

theorem Run.last (a : Run A p n q) : A q := by
  induction a with
  | stop h => exact h
  | step _ _ _ ih => exact ih

theorem Run.join {k : Nat} (a : Run A p k q) (b : Run A q n r) : Run A p (k+n) r := by
  induction a with
  | stop => rw [Nat.zero_add]; exact b
  | step h s _ ih => rw [Nat.add_right_comm]; exact .step h s (ih b)

theorem Run.back (a : Run A p n q) : Run A q n p := by
  induction a with
  | stop h => exact .stop h
  | step h s a ih => exact ih.join (.step a.first s.back (.stop h))

theorem Run.mono {B : (I → Nat) → Prop} (h : ∀ p, A p → B p) (a : Run A p n q) :
    Run B p n q := by
  induction a with
  | stop k => exact .stop (h _ k)
  | step k s _ ih => exact .step (h _ k) s ih

/-- The plays counted here are the plays of `PairGates.Steps`. -/
theorem steps_run (lp : M.Legal p) : Steps M p q ↔ ∃ n, Run M.Legal p n q := by
  constructor
  · intro h
    induction h with
    | stop => exact ⟨0,.stop lp⟩
    | slide _ lq s _ ih => obtain ⟨n,a⟩ := ih lq; exact ⟨n+1,.step lp s a⟩
  · intro ⟨n,a⟩
    induction a with
    | stop => exact .stop _
    | step h s a ih => exact .slide h a.first s (ih a.first)

/-- Bar `i` makes one step that brings it nearer to its position in `t`. -/
structure Toward (i : I) (p q t : I → Nat) : Prop where
  slide : Slide i p q
  nearer : gap (q i) (t i) < gap (p i) (t i)

theorem total_same {f g : I → Nat} {l : List I} (h : ∀ j, j ∈ l → f j = g j) :
    total f l = total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total]
    rw [h a (List.mem_cons_self _ _),ih fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem total_step {f g : I → Nat} (nd : bars.Nodup) (mem : i ∈ bars)
    (rest : ∀ j, j ≠ i → f j = g j) : total f bars + g i = total g bars + f i := by
  induction bars with
  | nil => cases mem
  | cons a l ih =>
    have nd := List.nodup_cons.mp nd
    by_cases h : i = a
    · subst h
      have same : total f l = total g l :=
        total_same fun j hj => rest j fun e => nd.1 (e ▸ hj)
      simp only [total]; omega
    · have := ih nd.2 (by cases mem with
        | head => exact absurd rfl h
        | tail _ m => exact m)
      have := rest a (Ne.symm h)
      simp only [total]; omega

theorem dist_slide (nd : bars.Nodup) (mem : i ∈ bars) (h : Slide i p q) (t : I → Nat) :
    dist p t bars + gap (q i) (t i) = dist q t bars + gap (p i) (t i) :=
  total_step (f := fun i => gap (p i) (t i)) (g := fun i => gap (q i) (t i)) nd mem
    fun j ne => by show gap (p j) (t j) = gap (q j) (t j); rw [h.rest j ne]

theorem dist_self (p : I → Nat) (bars : List I) : dist p p bars = 0 := by
  unfold dist
  induction bars with
  | nil => rfl
  | cons a l ih => simp only [total,gap] at *; omega

theorem dist_zero (h : dist p q bars = 0) : ∀ i, i ∈ bars → p i = q i := by
  unfold dist at h
  induction bars with
  | nil => intro i m; cases m
  | cons a l ih =>
    simp only [total,gap] at h ih
    intro i m
    cases m with
    | head => omega
    | tail _ m => exact ih (by omega) i m

theorem Toward.drop (nd : bars.Nodup) (mem : i ∈ bars) (h : Toward i p q t) :
    dist p t bars = dist q t bars + 1 := by
  have a := dist_slide nd mem h.slide t
  have b := h.nearer
  have c := h.slide.one
  unfold gap at a b; omega

/-- No play is shorter than the sum of the distances, whatever the rules. -/
theorem Run.long (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (a : Run A p n q) :
    dist p q bars ≤ n := by
  induction a with
  | stop => rw [dist_self]; exact Nat.le_refl _
  | @step p q r i n _ s _ ih =>
    have a := dist_slide nd (every i) s r
    have c := s.one
    unfold gap at a; omega

/-! ## Greedy play on a set of poses that is closed under medians -/

/-- The median of three poses of the set is in the set. -/
def Closed (A : (I → Nat) → Prop) : Prop := ∀ p q r, A p → A q → A r → A (median p q r)

/-- Between different poses joined by a play some bar has a step toward its goal. -/
def Helped (A : (I → Nat) → Prop) : Prop :=
  ∀ p t n, Run A p n t → p ≠ t → ∃ i q, A q ∧ Toward i p q t

theorem median_slide (h : Slide i p q) (s t : I → Nat) :
    median q s t = median p s t ∨ Slide i (median p s t) (median q s t) := by
  have rest : ∀ j, j ≠ i → median q s t j = median p s t j := fun j ne => by
    show mid (q j) (s j) (t j) = mid (p j) (s j) (t j); rw [h.rest j ne]
  have a := mid_step (b := s i) (c := t i) h.one
  by_cases e : mid (q i) (s i) (t i) = mid (p i) (s i) (t i)
  · refine Or.inl (funext fun j => ?_)
    by_cases k : j = i
    · subst k; exact e
    · exact rest j k
  · exact Or.inr ⟨a.resolve_left e,rest⟩

theorem helped_of_closed (cl : Closed A) : Helped A := by
  intro s t n a ne
  have hs := a.first
  have ht := a.last
  have key : ∀ {p n t'}, Run A p n t' → t' = t → median p s t = s →
      ∃ i q, A q ∧ Toward i s q t := by
    intro p n t' a
    induction a with
    | @stop p _ =>
      intro e h
      subst e
      refine absurd ?_ ne
      rw [← h]; funext i
      show mid (p i) (s i) (p i) = p i
      unfold mid; omega
    | @step p q r i n _ sl a ih =>
      intro e h
      cases median_slide sl s t with
      | inl same => exact ih e (same.trans h)
      | inr move =>
        rw [h] at move
        refine ⟨i,median q s t,cl _ _ _ a.first hs ht,move,?_⟩
        have one := move.one
        have eq : median q s t i = mid (q i) (s i) (t i) := rfl
        rw [eq] at one ⊢
        have := mid_cases (q i) (s i) (t i)
        unfold Btw at this
        unfold gap
        omega
  exact key a rfl (funext fun i => by show mid (s i) (s i) (t i) = s i; unfold mid; omega)

theorem shortest_of_helped (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Helped A) :
    ∀ k p n, dist p t bars = k → Run A p n t → Run A p k t := by
  intro k
  induction k with
  | zero =>
    intro p n e a
    have : p = t := funext fun i => dist_zero e i (every i)
    subst this; exact .stop a.first
  | succ k ih =>
    intro p n e a
    have ne : p ≠ t := by intro e'; subst e'; rw [dist_self] at e; cases e
    obtain ⟨i,q,hq,tw⟩ := h p t n a ne
    have d := tw.drop nd (every i)
    exact .step a.first tw.slide (ih q (n+1) (by omega) (.step hq tw.slide.back a))

/-! ## Corner contacts -/

/-- One side of a position, together with the position. If `up` is true these are the position
and all higher ones, otherwise the position and all lower ones. -/
structure Side where
  up : Bool
  pos : Nat

def Side.has : Side → Nat → Prop
  | ⟨true,a⟩, x => a ≤ x
  | ⟨false,a⟩, x => x ≤ a

instance : ∀ (e : Side) (x : Nat), Decidable (e.has x)
  | ⟨true,a⟩, x => inferInstanceAs (Decidable (a ≤ x))
  | ⟨false,a⟩, x => inferInstanceAs (Decidable (x ≤ a))

theorem Side.self (a : Bool) (x : Nat) : (Side.mk a x).has x := by
  cases a <;> exact Nat.le_refl _

theorem Side.two {e : Side} {x y z : Nat} (h : e.has (mid x y z)) :
    (e.has x ∧ e.has y) ∨ (e.has x ∧ e.has z) ∨ (e.has y ∧ e.has z) := by
  obtain ⟨u,a⟩ := e
  cases u <;> simp only [Side.has] at * <;> unfold mid at h <;> omega

/-- A corner contact. Bar `i` may not be on side `a` while bar `j` is on side `b`. -/
structure Corner (I : Type u) where
  i : I
  j : I
  a : Side
  b : Side

def Corner.hits (c : Corner I) (p : I → Nat) : Prop := c.a.has (p c.i) ∧ c.b.has (p c.j)

/-- The machine with the given last positions and the given corner contacts. -/
def corners (top : I → Nat) (L : List (Corner I)) : Machine I where
  top := top
  ok i j x y := ∀ c, c ∈ L → c.i = i → c.j = j → ¬(c.a.has x ∧ c.b.has y)

theorem corners_legal {top : I → Nat} {L : List (Corner I)} :
    (corners top L).Legal p ↔ (∀ i, p i ≤ top i) ∧ ∀ c, c ∈ L → c.i ≠ c.j → ¬c.hits p := by
  constructor
  · intro h
    exact ⟨h.low,fun c m ne => h.fit c.i c.j ne c m rfl rfl⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro i j ne c m hi hj
    subst hi; subst hj
    exact h.2 c m ne

/-- Every contact of the machine is a corner. Two positions that may not occur together lie in a
corner of the two tracks that is blocked as a whole. -/
def OnlyCorners (M : Machine I) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, x ≤ M.top i → y ≤ M.top j → ¬M.ok i j x y →
    ∃ a b : Side, a.has x ∧ b.has y ∧ ∀ x' y', x' ≤ M.top i → y' ≤ M.top j →
      a.has x' → b.has y' → ¬M.ok i j x' y'

theorem corners_only (top : I → Nat) (L : List (Corner I)) : OnlyCorners (corners top L) := by
  intro i j _ x y _ _ bad
  have : ∃ c, c ∈ L ∧ c.i = i ∧ c.j = j ∧ c.a.has x ∧ c.b.has y := by
    apply Classical.byContradiction
    intro none
    exact bad fun c m hi hj h => none ⟨c,m,hi,hj,h.1,h.2⟩
  obtain ⟨c,m,hi,hj,ha,hb⟩ := this
  exact ⟨c.a,c.b,ha,hb,fun x' y' _ _ ha' hb' ok => ok c m hi hj ⟨ha',hb'⟩⟩

theorem median_low {T : I → Nat} (hp : ∀ i, p i ≤ T i) (hq : ∀ i, q i ≤ T i)
    (hr : ∀ i, r i ≤ T i) (i : I) : median p q r i ≤ T i := by
  have a := hp i; have b := hq i; have c := hr i
  show mid (p i) (q i) (r i) ≤ T i
  unfold mid; omega

/-- With corner contacts the median of three legal poses is legal. -/
theorem median_legal (h : OnlyCorners M) : Closed M.Legal := by
  intro p q r hp hq hr
  have le := median_low hp.low hq.low hr.low
  refine ⟨le,fun i j ne => ?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,b,ha,hb,all⟩ := h i j ne _ _ (le i) (le j) bad
  have x := Side.two ha
  have y := Side.two hb
  have kill : ∀ {z}, M.Legal z → ¬(a.has (z i) ∧ b.has (z j)) := fun hz k =>
    all _ _ (hz.low i) (hz.low j) k.1 k.2 (hz.fit i j ne)
  have kp := kill hp
  have kq := kill hq
  have kr := kill hr
  rcases x with x | x | x <;> rcases y with y | y | y <;>
    first
      | exact kp ⟨x.1,y.1⟩
      | exact kq ⟨x.2,y.1⟩
      | exact kq ⟨x.1,y.2⟩
      | exact kq ⟨x.1,y.1⟩
      | exact kr ⟨x.2,y.2⟩

/-- A goal that can be reached is reached by a play whose length is the sum of the distances of
the bars, and by no shorter one. -/
theorem shortest_play (h : OnlyCorners M) (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (lp : M.Legal p) (go : Steps M p t) :
    Least (fun n => Run M.Legal p n t) (dist p t bars) := by
  obtain ⟨n,a⟩ := (steps_run lp).mp go
  exact ⟨shortest_of_helped nd every (helped_of_closed (median_legal h)) _ p n rfl a,
    fun k b => b.long nd every⟩

/-- Every legal step that brings a bar nearer to its goal begins a shortest play. -/
theorem helpful_is_safe (h : OnlyCorners M) (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (lp : M.Legal p) (go : Steps M p t) (lq : M.Legal q) (tw : Toward i p q t) :
    ∃ n, Run M.Legal q n t ∧ Least (fun k => Run M.Legal p k t) (n+1) := by
  obtain ⟨n,a⟩ := (steps_run lp).mp go
  have back : Run M.Legal q (n+1) t := .step lq tw.slide.back a
  have b := shortest_of_helped nd every (helped_of_closed (median_legal h)) _ q _ rfl back
  refine ⟨dist q t bars,b,?_⟩
  rw [← tw.drop nd (every i)]
  exact shortest_play h nd every lp go

/-- If no bar has such a step before the goal then the goal cannot be reached. -/
theorem stuck_means_never (h : OnlyCorners M) (lp : M.Legal p) (ne : p ≠ t)
    (stuck : ∀ i q, M.Legal q → ¬Toward i p q t) : ¬Steps M p t := by
  intro go
  obtain ⟨n,a⟩ := (steps_run lp).mp go
  obtain ⟨i,q,lq,tw⟩ := helped_of_closed (median_legal h) p t n a ne
  exact stuck i q lq tw

/-! ## A closed set is cut out by corners -/

/-- Any two poses of the set are joined by single steps. -/
def Joined (A : (I → Nat) → Prop) : Prop := ∀ p q, A p → A q → ∃ n, Run A p n q

theorem Run.meets (a : Run A p n q) (i : I) {x : Nat} (h : Btw (p i) x (q i)) :
    ∃ r, A r ∧ r i = x := by
  induction a with
  | @stop p hp => exact ⟨p,hp,by unfold Btw at h; omega⟩
  | @step p q r j n hp sl _ ih =>
    by_cases e : p i = x
    · exact ⟨p,hp,e⟩
    · refine ih ?_
      by_cases k : i = j
      · subst k
        have := sl.one
        unfold Btw at *; omega
      · rw [sl.rest i k]; exact h

/-- Two bars. The opposite corner supplies the third pose of a median. -/
theorem fit_pair (cl : Closed A) (one : ∀ i, ∃ p, A p ∧ p i = r i)
    (two : ∀ i j, i ≠ j → ∀ a b : Bool,
      ∃ p, A p ∧ (Side.mk a (r i)).has (p i) ∧ (Side.mk b (r j)).has (p j))
    (i j : I) : ∃ p, A p ∧ p i = r i ∧ p j = r j := by
  by_cases e : i = j
  · subst e
    obtain ⟨p,hp,h⟩ := one i
    exact ⟨p,hp,h,h⟩
  obtain ⟨u,hu,ui⟩ := one i
  obtain ⟨v,hv,vj⟩ := one j
  have choose : ∀ x y, ∃ a : Bool, ∀ z, (Side.mk a y).has z → Btw x y z := by
    intro x y
    by_cases k : x ≤ y
    · exact ⟨true,fun z h => .inl ⟨k,h⟩⟩
    · exact ⟨false,fun z h => .inr ⟨h,by omega⟩⟩
  obtain ⟨a,ha⟩ := choose (v i) (r i)
  obtain ⟨b,hb⟩ := choose (u j) (r j)
  obtain ⟨z,hz,zi,zj⟩ := two i j e a b
  have zi := ha _ zi
  have zj := hb _ zj
  refine ⟨median u v z,cl _ _ _ hu hv hz,?_,?_⟩
  · show mid (u i) (v i) (z i) = r i
    rw [ui]; unfold Btw at zi; unfold mid; omega
  · show mid (u j) (v j) (z j) = r j
    rw [vj]; unfold Btw at zj; unfold mid; omega

/-- Three or more bars. Leave out one bar at a time and take the median. -/
theorem fit_all (cl : Closed A) (some : ∃ p, A p)
    (pairs : ∀ i j, ∃ p, A p ∧ p i = r i ∧ p j = r j) :
    ∀ n (S : List I), S.length ≤ n → ∃ p, A p ∧ ∀ i, i ∈ S → p i = r i := by
  intro n
  induction n with
  | zero =>
    intro S h
    have : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    obtain ⟨p,hp⟩ := some
    exact ⟨p,hp,fun i m => by cases m⟩
  | succ n ih =>
    intro S h
    match S, h with
    | [], _ =>
      obtain ⟨p,hp⟩ := some
      exact ⟨p,hp,fun i m => by cases m⟩
    | [i], _ =>
      obtain ⟨p,hp,a,_⟩ := pairs i i
      refine ⟨p,hp,fun k m => ?_⟩
      rw [List.mem_singleton] at m
      subst m; exact a
    | [i,j], _ =>
      obtain ⟨p,hp,a,b⟩ := pairs i j
      refine ⟨p,hp,fun k m => ?_⟩
      simp only [List.mem_cons,List.mem_singleton] at m
      rcases m with m | m | m
      · subst m; exact a
      · subst m; exact b
      · cases m
    | i :: j :: k :: T, h =>
      simp only [List.length_cons] at h
      obtain ⟨x,hx,ex⟩ := ih (j :: k :: T) (by simp only [List.length_cons]; omega)
      obtain ⟨y,hy,ey⟩ := ih (i :: k :: T) (by simp only [List.length_cons]; omega)
      obtain ⟨z,hz,ez⟩ := ih (i :: j :: T) (by simp only [List.length_cons]; omega)
      refine ⟨median x y z,cl _ _ _ hx hy hz,fun l m => ?_⟩
      have two : (x l = r l ∧ y l = r l) ∨ (x l = r l ∧ z l = r l) ∨
          (y l = r l ∧ z l = r l) := by
        simp only [List.mem_cons] at m ex ey ez
        rcases m with m | m | m | m
        · exact .inr (.inr ⟨ey l (.inl m),ez l (.inl m)⟩)
        · exact .inr (.inl ⟨ex l (.inl m),ez l (.inr (.inl m))⟩)
        · exact .inl ⟨ex l (.inr (.inl m)),ey l (.inr (.inl m))⟩
        · exact .inl ⟨ex l (.inr (.inr m)),ey l (.inr (.inr m))⟩
      show mid (x l) (y l) (z l) = r l
      unfold mid; omega

/-- Let a set be closed under medians and joined by single steps. Every pose outside it, with
every bar within the range that the set uses, lies in a corner of two bars that the set avoids. -/
theorem corner_cut (every : ∀ i, i ∈ bars) (cl : Closed A) (jo : Joined A) (some : ∃ p, A p)
    (range : ∀ i, ∃ p q, A p ∧ A q ∧ p i ≤ r i ∧ r i ≤ q i) (out : ¬A r) :
    ∃ i j a b, i ≠ j ∧
      ∀ p, A p → ¬((Side.mk a (r i)).has (p i) ∧ (Side.mk b (r j)).has (p j)) := by
  apply Classical.byContradiction
  intro none
  apply out
  have two : ∀ i j, i ≠ j → ∀ a b : Bool,
      ∃ p, A p ∧ (Side.mk a (r i)).has (p i) ∧ (Side.mk b (r j)).has (p j) := by
    intro i j ne a b
    apply Classical.byContradiction
    intro no
    exact none ⟨i,j,a,b,ne,fun p hp h => no ⟨p,hp,h.1,h.2⟩⟩
  have one : ∀ i, ∃ p, A p ∧ p i = r i := by
    intro i
    obtain ⟨p,q,hp,hq,h,k⟩ := range i
    obtain ⟨n,a⟩ := jo p q hp hq
    exact a.meets i (.inl ⟨h,k⟩)
  obtain ⟨p,hp,e⟩ := fit_all cl some (fit_pair cl one two) _ bars (Nat.le_refl _)
  have : p = r := funext fun i => e i (every i)
  exact this ▸ hp

open Classical in
/-- All corners within the tracks that the set avoids. -/
noncomputable def avoided (A : (I → Nat) → Prop) (top : I → Nat) (bars : List I) :
    List (Corner I) :=
  (bars.bind fun i => bars.bind fun j => [true,false].bind fun a => [true,false].bind fun b =>
    (List.range (top i + 1)).bind fun x => (List.range (top j + 1)).map fun y =>
      (⟨i,j,⟨a,x⟩,⟨b,y⟩⟩ : Corner I)).filter fun c => decide (∀ p, A p → ¬c.hits p)

open Classical in
theorem avoided_hits {top : I → Nat} {c : Corner I} (m : c ∈ avoided A top bars) :
    ∀ p, A p → ¬c.hits p := by
  have := (List.mem_filter.mp m).2
  exact of_decide_eq_true this

open Classical in
theorem mem_avoided {top : I → Nat} (every : ∀ i, i ∈ bars) (a b : Bool) {x y : Nat}
    (hx : x ≤ top i) (hy : y ≤ top j)
    (no : ∀ p, A p → ¬((Side.mk a x).has (p i) ∧ (Side.mk b y).has (p j))) :
    (⟨i,j,⟨a,x⟩,⟨b,y⟩⟩ : Corner I) ∈ avoided A top bars := by
  have flag : ∀ a : Bool, a ∈ [true,false] := by intro a; cases a <;> simp
  refine List.mem_filter.mpr ⟨?_,decide_eq_true no⟩
  simp only [List.mem_bind,List.mem_map]
  exact ⟨i,every i,j,every j,a,flag a,b,flag b,x,List.mem_range.mpr (by omega),
    y,List.mem_range.mpr (by omega),rfl⟩

/-- Let there be at least two bars. Every set of poses that is closed under medians and joined by
single steps is the set of legal poses of a machine with corner contacts only. -/
theorem corners_of_closed (every : ∀ i, i ∈ bars) (cl : Closed A) (jo : Joined A)
    (some : ∃ p, A p) (top : I → Nat) (low : ∀ p, A p → ∀ i, p i ≤ top i)
    (other : ∀ i : I, ∃ j, j ≠ i) :
    ∃ L : List (Corner I), ∀ r, (corners top L).Legal r ↔ A r := by
  refine ⟨avoided A top bars,fun r => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rw [corners_legal] at h
    apply Classical.byContradiction
    intro out
    by_cases range : ∀ i, ∃ p q, A p ∧ A q ∧ p i ≤ r i ∧ r i ≤ q i
    · obtain ⟨i,j,a,b,ne,no⟩ := corner_cut every cl jo some range out
      exact h.2 _ (mem_avoided every a b (h.1 i) (h.1 j) no) ne
        ⟨Side.self _ _,Side.self _ _⟩
    · have : ∃ i, ∀ p q, A p → A q → p i ≤ r i → ¬r i ≤ q i := by
        apply Classical.byContradiction
        intro none
        apply range
        intro i
        apply Classical.byContradiction
        intro no
        exact none ⟨i,fun p q hp hq h k => no ⟨p,q,hp,hq,h,k⟩⟩
      obtain ⟨i,hi⟩ := this
      obtain ⟨j,hj⟩ := other i
      obtain ⟨z,hz⟩ := some
      by_cases k : z i ≤ r i
      · exact h.2 _ (mem_avoided every true true (h.1 i) (Nat.zero_le (top j))
          fun p hp c => hi z p hz hp k c.1) (Ne.symm hj) ⟨Side.self _ _,Nat.zero_le _⟩
      · exact h.2 _ (mem_avoided every false true (h.1 i) (Nat.zero_le (top j))
          fun p hp c => hi p z hp hz c.1 (by omega)) (Ne.symm hj)
          ⟨Side.self _ _,Nat.zero_le _⟩
  · rw [corners_legal]
    exact ⟨low r h,fun c m _ => avoided_hits m r h⟩

/-! ## Studs at the ends of tracks -/

/-- If every stud has both bars at an end of their tracks then every contact is a corner. -/
theorem ends_are_corners (h : ∀ i j, i ≠ j → ∀ x y, x ≤ M.top i → y ≤ M.top j →
    ¬M.ok i j x y → (x = 0 ∨ x = M.top i) ∧ (y = 0 ∨ y = M.top j)) : OnlyCorners M := by
  intro i j ne x y hx hy bad
  obtain ⟨ex,ey⟩ := h i j ne x y hx hy bad
  have side : ∀ {x T}, x = 0 ∨ x = T →
      ∃ a : Side, a.has x ∧ ∀ x', x' ≤ T → a.has x' → x' = x := by
    intro x T e
    cases e with
    | inl e => exact ⟨⟨false,0⟩,Nat.le_of_eq e,fun x' _ k => by
        have k : x' ≤ 0 := k
        omega⟩
    | inr e => exact ⟨⟨true,T⟩,Nat.le_of_eq e.symm,fun x' l k => by
        have k : T ≤ x' := k
        omega⟩
  obtain ⟨a,ha,ua⟩ := side ex
  obtain ⟨b,hb,ub⟩ := side ey
  exact ⟨a,b,ha,hb,fun x' y' hx' hy' p q => by rw [ua x' hx' p,ub y' hy' q]; exact bad⟩

/-- With two positions per bar every contact is a corner. -/
theorem two_places_corners (h : ∀ i, M.top i ≤ 1) : OnlyCorners M :=
  ends_are_corners fun i j _ x y hx hy _ => by
    have a := h i
    have b := h j
    omega

/-! ## The graph of poses is a median graph -/

/-- The number `n` is the distance of two poses in the graph of poses and steps. -/
def Far (A : (I → Nat) → Prop) (p q : I → Nat) (n : Nat) : Prop :=
  Least (fun k => Run A p k q) n

/-- The pose `m` lies on a shortest play from `p` to `q`. -/
def Amid (A : (I → Nat) → Prop) (p m q : I → Nat) : Prop :=
  ∃ a b, Far A p m a ∧ Far A m q b ∧ Far A p q (a+b)

theorem far_iff (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Helped A) {k : Nat}
    (a : Run A p k q) : Far A p q n ↔ n = dist p q bars := by
  have f : Far A p q (dist p q bars) :=
    ⟨shortest_of_helped nd every h _ p k rfl a,fun k b => b.long nd every⟩
  constructor
  · intro g; exact Nat.le_antisymm (g.2 _ f.1) (f.2 _ g.1)
  · intro e; rw [e]; exact f

theorem dist_add (p m q : I → Nat) (l : List I) : dist p q l ≤ dist p m l + dist m q l ∧
    (dist p m l + dist m q l = dist p q l ↔ ∀ i, i ∈ l → Btw (p i) (m i) (q i)) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _,fun _ i h => by cases h,fun _ => rfl⟩
  | cons a l ih =>
    have e1 : dist p q (a :: l) = gap (p a) (q a) + dist p q l := rfl
    have e2 : dist p m (a :: l) = gap (p a) (m a) + dist p m l := rfl
    have e3 : dist m q (a :: l) = gap (m a) (q a) + dist m q l := rfl
    have tri : gap (p a) (q a) ≤ gap (p a) (m a) + gap (m a) (q a) := by unfold gap; omega
    have iff : gap (p a) (m a) + gap (m a) (q a) = gap (p a) (q a) ↔
        Btw (p a) (m a) (q a) := by unfold gap Btw; omega
    have le := ih.1
    refine ⟨by omega,?_,?_⟩
    · intro h i mem
      cases mem with
      | head => exact iff.mp (by omega)
      | tail _ mem => exact ih.2.mp (by omega) i mem
    · intro h
      have x := iff.mpr (h a (List.mem_cons_self _ _))
      have y := ih.2.mpr fun i mem => h i (List.mem_cons_of_mem _ mem)
      omega

theorem amid_iff (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Helped A) {m : I → Nat}
    {k l : Nat} (a : Run A p k m) (b : Run A m l q) :
    Amid A p m q ↔ ∀ i, Btw (p i) (m i) (q i) := by
  have c := a.join b
  constructor
  · intro ⟨x,y,fx,fy,fz⟩ i
    have ex := (far_iff nd every h a).mp fx
    have ey := (far_iff nd every h b).mp fy
    have ez := (far_iff nd every h c).mp fz
    exact (dist_add p m q bars).2.mp (by omega) i (every i)
  · intro all
    refine ⟨_,_,(far_iff nd every h a).mpr rfl,(far_iff nd every h b).mpr rfl,
      (far_iff nd every h c).mpr ?_⟩
    exact (dist_add p m q bars).2.mpr fun i _ => all i

/-- Medians carry a play to a play. -/
theorem median_run (cl : Closed A) (hs : A s) (ht : A t) (a : Run A p n q) :
    ∃ k, Run A (median p s t) k (median q s t) := by
  induction a with
  | stop hp => exact ⟨0,.stop (cl _ _ _ hp hs ht)⟩
  | step hp sl _ ih =>
    obtain ⟨k,b⟩ := ih
    cases median_slide sl s t with
    | inl e => exact ⟨k,e ▸ b⟩
    | inr sl => exact ⟨k+1,.step (cl _ _ _ hp hs ht) sl b⟩

/-- For three poses joined by plays exactly one pose lies on shortest plays between each two of
them. It is their median. -/
theorem median_graph (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (cl : Closed A) {k l : Nat}
    (a : Run A p k q) (b : Run A p l r) :
    (Amid A p (median p q r) q ∧ Amid A q (median p q r) r ∧ Amid A p (median p q r) r) ∧
    ∀ m, Amid A p m q → Amid A q m r → Amid A p m r → m = median p q r := by
  have h := helped_of_closed cl
  obtain ⟨n,c⟩ := median_run cl a.last b.last a
  have e : median q q r = q := funext fun i => by
    show mid (q i) (q i) (r i) = q i
    unfold mid; omega
  rw [e] at c
  have toP := c.join a.back
  have toR := toP.join b
  refine ⟨⟨(amid_iff nd every h toP.back c).mpr fun i => ?_,
    (amid_iff nd every h c.back toR).mpr fun i => ?_,
    (amid_iff nd every h toP.back toR).mpr fun i => ?_⟩,?_⟩
  · show Btw (p i) (mid (p i) (q i) (r i)) (q i); unfold Btw mid; omega
  · show Btw (q i) (mid (p i) (q i) (r i)) (r i); unfold Btw mid; omega
  · show Btw (p i) (mid (p i) (q i) (r i)) (r i); unfold Btw mid; omega
  · intro m x y z
    have bx : ∀ i, Btw (p i) (m i) (q i) := by
      obtain ⟨_,_,f,g,_⟩ := id x
      exact (amid_iff nd every h f.1 g.1).mp x
    have bY : ∀ i, Btw (q i) (m i) (r i) := by
      obtain ⟨_,_,f,g,_⟩ := id y
      exact (amid_iff nd every h f.1 g.1).mp y
    have bz : ∀ i, Btw (p i) (m i) (r i) := by
      obtain ⟨_,_,f,g,_⟩ := id z
      exact (amid_iff nd every h f.1 g.1).mp z
    funext i
    have x := bx i
    have y := bY i
    have z := bz i
    show m i = mid (p i) (q i) (r i)
    unfold Btw at x y z
    unfold mid; omega

/-! ## Greedy play works only with corners -/

/-- Greedy play never gets stuck among the poses that can be reached from `s`. Whenever two of
them differ, some legal step brings a bar of the first nearer to its position in the second. -/
def NeverStuck (M : Machine I) (s : I → Nat) : Prop :=
  ∀ p q, Steps M s p → Steps M s q → p ≠ q → ∃ i p', M.Legal p' ∧ Toward i p p' q

theorem reach_run (ls : M.Legal s) (hp : Steps M s p) (a : Run M.Legal p n q) :
    Run (fun p => Steps M s p) p n q := by
  induction a with
  | stop _ => exact .stop hp
  | step lp sl a ih =>
    obtain ⟨k,b⟩ := (steps_run ls).mp hp
    exact .step hp sl (ih ((steps_run ls).mpr ⟨k+1,b.join (.step lp sl (.stop a.first))⟩))

theorem reach_legal (ls : M.Legal s) (hp : Steps M s p) : M.Legal p := by
  obtain ⟨_,a⟩ := (steps_run ls).mp hp
  exact a.last

theorem reach_joined (ls : M.Legal s) : Joined (fun p => Steps M s p) := by
  intro p q hp hq
  obtain ⟨_,a⟩ := (steps_run ls).mp hp
  obtain ⟨_,b⟩ := (steps_run ls).mp hq
  exact ⟨_,reach_run ls hp (a.back.join b)⟩

theorem reach_step (ls : M.Legal s) (hp : Steps M s p) (lq : M.Legal q) (sl : Slide i p q) :
    Steps M s q := by
  obtain ⟨_,a⟩ := (steps_run ls).mp hp
  exact (steps_run ls).mpr ⟨_,a.join (.step a.last sl (.stop lq))⟩

/-- Greedy play from `u` to `v` passes every position between on bar `i`, and every bar stays
between its two positions. -/
theorem pass (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (ls : M.Legal s) (g : NeverStuck M s)
    {v : I → Nat} (hv : Steps M s v) (i : I) (x : Nat) :
    ∀ n u, dist u v bars = n → Steps M s u → Btw (u i) x (v i) →
      ∃ w, Steps M s w ∧ w i = x ∧ ∀ j, Btw (u j) (w j) (v j) := by
  intro n
  induction n with
  | zero =>
    intro u e hu h
    have uv := dist_zero e
    refine ⟨u,hu,?_,fun j => .inl ⟨Nat.le_refl _,Nat.le_of_eq (uv j (every j))⟩⟩
    have := uv i (every i)
    unfold Btw at h; omega
  | succ n ih =>
    intro u e hu h
    by_cases k : u i = x
    · refine ⟨u,hu,k,fun j => ?_⟩
      unfold Btw; omega
    · have ne : u ≠ v := by intro c; subst c; rw [dist_self] at e; cases e
      obtain ⟨j,u',lu,tw⟩ := g u v hu hv ne
      have d := tw.drop nd (every j)
      have near : ∀ l, Btw (u l) (u' l) (v l) ∧ (u' l = u l ∨ u' l = u l + 1 ∨ u l = u' l + 1) := by
        intro l
        by_cases c : l = j
        · subst c
          have a := tw.nearer
          have b := tw.slide.one
          unfold gap at a
          unfold Btw; omega
        · rw [tw.slide.rest l c]
          unfold Btw; omega
      obtain ⟨w,hw,wi,wb⟩ := ih u' (by omega) (reach_step ls hu lu tw.slide) (by
        have := near i
        unfold Btw at *; omega)
      refine ⟨w,hw,wi,fun l => ?_⟩
      have a := near l
      have b := wb l
      unfold Btw at *; omega

/-- Three poses, one with the wanted position on bar `i`, one with the wanted position on bar
`j`, the third on the opposite sides. Then some reachable pose has both positions. -/
theorem both (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (ls : M.Legal s) (g : NeverStuck M s)
    {u v z : I → Nat} (hu : Steps M s u) (hv : Steps M s v) (hz : Steps M s z)
    (a : Btw (v i) (u i) (z i)) (b : Btw (u j) (v j) (z j)) :
    ∃ w, Steps M s w ∧ w i = u i ∧ w j = v j := by
  obtain ⟨w,hw,wj,wb⟩ := pass nd every ls g hu j (v j) _ z rfl hz (by
    unfold Btw at *; omega)
  have wi := wb i
  obtain ⟨y,hy,yi,yb⟩ := pass nd every ls g hv i (u i) _ w rfl hw (by
    unfold Btw at *; omega)
  have yj := yb j
  refine ⟨y,hy,yi,?_⟩
  unfold Btw at yj; omega

/-- If greedy play never gets stuck then the reachable poses are closed under medians. -/
theorem closed_of_never_stuck (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (ls : M.Legal s)
    (g : NeverStuck M s) : Closed (fun p => Steps M s p) := by
  have pair : ∀ {p q r} (i j : I), Steps M s p → Steps M s q → Steps M s r →
      ∃ w, Steps M s w ∧ w i = median p q r i ∧ w j = median p q r j := by
    intro p q r i j hp hq hr
    have a : (mid (p i) (q i) (r i) = _ ∧ _) ∨ _ := mid_cases (p i) (q i) (r i)
    have b : (mid (p j) (q j) (r j) = _ ∧ _) ∨ _ := mid_cases (p j) (q j) (r j)
    have flip : ∀ {a x b}, Btw a x b → Btw b x a := fun h => Or.symm h
    show ∃ w, Steps M s w ∧ w i = mid (p i) (q i) (r i) ∧ w j = mid (p j) (q j) (r j)
    rcases a with ⟨e,a⟩ | ⟨e,a⟩ | ⟨e,a⟩ <;> rcases b with ⟨f,b⟩ | ⟨f,b⟩ | ⟨f,b⟩ <;> rw [e,f]
    · exact ⟨p,hp,rfl,rfl⟩
    · exact both nd every ls g hp hq hr a b
    · exact both nd every ls g hp hr hq (flip a) b
    · exact both nd every ls g hq hp hr a b
    · exact ⟨q,hq,rfl,rfl⟩
    · exact both nd every ls g hq hr hp (flip a) (flip b)
    · exact both nd every ls g hr hp hq a (flip b)
    · exact both nd every ls g hr hq hp (flip a) (flip b)
    · exact ⟨r,hr,rfl,rfl⟩
  have legal : ∀ {p q r}, Steps M s p → Steps M s q → Steps M s r →
      M.Legal (median p q r) := by
    intro p q r hp hq hr
    refine ⟨median_low (reach_legal ls hp).low (reach_legal ls hq).low (reach_legal ls hr).low,
      fun i j ne => ?_⟩
    obtain ⟨w,hw,wi,wj⟩ := pair i j hp hq hr
    rw [← wi,← wj]
    exact (reach_legal ls hw).fit i j ne
  intro p q r hp hq hr
  obtain ⟨n,a⟩ := reach_joined ls p q hp hq
  have move : ∀ {p n t}, Run (fun p => Steps M s p) p n t →
      ∃ k, Run M.Legal (median p q r) k (median t q r) := by
    intro p n t a
    induction a with
    | stop hp => exact ⟨0,.stop (legal hp hq hr)⟩
    | step hp sl _ ih =>
      obtain ⟨k,b⟩ := ih
      cases median_slide sl q r with
      | inl e => exact ⟨k,e ▸ b⟩
      | inr sl => exact ⟨k+1,.step (legal hp hq hr) sl b⟩
  obtain ⟨k,b⟩ := move a
  have e : median q q r = q := funext fun i => by
    show mid (q i) (q i) (r i) = q i
    unfold mid; omega
  rw [e] at b
  obtain ⟨l,c⟩ := (steps_run ls).mp hq
  exact (steps_run ls).mpr ⟨l+k,c.join b.back⟩

/-- Take any machine with pair rules, at least two bars and a legal start. Greedy play never gets
stuck among the poses that can be reached exactly when these are the legal poses of a machine
with the same tracks and corner contacts only. -/
theorem greedy_iff_corners (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (ls : M.Legal s)
    (other : ∀ i : I, ∃ j, j ≠ i) :
    NeverStuck M s ↔ ∃ L : List (Corner I), ∀ p, (corners M.top L).Legal p ↔ Steps M s p := by
  constructor
  · intro g
    exact corners_of_closed every (closed_of_never_stuck nd every ls g) (reach_joined ls)
      ⟨s,.stop s⟩ M.top (fun p hp => (reach_legal ls hp).low) other
  · intro ⟨L,h⟩ p q hp hq ne
    have cl : Closed (fun p => Steps M s p) := by
      intro p q r hp hq hr
      exact (h _).mp (median_legal (corners_only M.top L) p q r ((h p).mpr hp) ((h q).mpr hq)
        ((h r).mpr hr))
    obtain ⟨n,a⟩ := reach_joined ls p q hp hq
    obtain ⟨i,p',hp',tw⟩ := helped_of_closed cl p q n a ne
    exact ⟨i,p',reach_legal ls hp',tw⟩

end

end CornerContacts
