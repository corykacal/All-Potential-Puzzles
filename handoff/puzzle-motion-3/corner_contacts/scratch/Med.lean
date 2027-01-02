-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import CornerContacts
/-!
The pose graphs of machines with corner contacts are exactly the finite median graphs.

A median graph is a connected graph in which for every three vertices exactly one vertex lies on
shortest paths between each two of them.

* `pose_graphs`: a finite graph is a median graph exactly when it is the graph of poses and steps
  of a machine on finitely many bars with corner contacts whose legal poses are joined.
* `machine_of_median`: two positions per bar are enough. There is one bar for each way to cut the
  graph in two along an edge.

Needs PairGates.lean and CornerContacts.lean. See research/bars/three_positions.md.
-/

namespace MedianGraphs

open PairGates CornerContacts

universe u

section

/-! ## Graphs and their distances -/

variable {V : Type u} {E : V → V → Prop} {d : V → V → Nat} {x y z a b m o : V} {n : Nat}

/-- A path with exactly `n` edges. -/
inductive Path (E : V → V → Prop) : V → Nat → V → Prop where
  | stay (x) : Path E x 0 x
  | go {x y z n} : E x y → Path E y n z → Path E x (n+1) z

/-- The number `n` is the distance of two vertices. -/
def Away (E : V → V → Prop) (x y : V) (n : Nat) : Prop := Least (fun k => Path E x k y) n

/-- The vertex `m` lies on a shortest path from `x` to `y`. -/
def On (E : V → V → Prop) (x m y : V) : Prop :=
  ∃ a b, Away E x m a ∧ Away E m y b ∧ Away E x y (a+b)

/-- A connected graph with exactly one median for every three vertices. -/
structure MedianGraph (E : V → V → Prop) : Prop where
  symm : ∀ x y, E x y → E y x
  loop : ∀ x, ¬E x x
  conn : ∀ x y, ∃ n, Path E x n y
  one : ∀ x y z, ∃ m, (On E x m y ∧ On E y m z ∧ On E x m z) ∧
    ∀ m', On E x m' y → On E y m' z → On E x m' z → m' = m

theorem Path.join {k : Nat} (p : Path E x k y) (q : Path E y n z) : Path E x (k+n) z := by
  induction p with
  | stay => rw [Nat.zero_add]; exact q
  | go e _ ih => rw [Nat.add_right_comm]; exact .go e (ih q)

theorem Path.back (sy : ∀ x y, E x y → E y x) (p : Path E x n y) : Path E y n x := by
  induction p with
  | stay => exact .stay _
  | go e _ ih => exact ih.join (.go (sy _ _ e) (.stay _))

theorem least_exists {C : Nat → Prop} (h : ∃ n, C n) : ∃ n, Least C n := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases k : ∃ m, m < n ∧ C m
    · obtain ⟨m,lt,hm⟩ := k
      exact ih m lt hm
    · exact ⟨n,hn,fun m hm => Nat.le_of_not_lt fun lt => k ⟨m,lt,hm⟩⟩

/-- What is used of the distance function of a median graph. -/
structure Geo (E : V → V → Prop) (d : V → V → Nat) : Prop where
  path : ∀ x y, Path E x (d x y) y
  zero : ∀ x y, d x y = 0 → x = y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  edge : ∀ x y, E x y ↔ d x y = 1
  near : ∀ x y, x ≠ y → ∃ z, d x z = 1 ∧ d z y + 1 = d x y
  one : ∀ x y z, ∃ m,
    (d x m + d m y = d x y ∧ d y m + d m z = d y z ∧ d x m + d m z = d x z) ∧
    ∀ m', d x m' + d m' y = d x y → d y m' + d m' z = d y z → d x m' + d m' z = d x z → m' = m

theorem geo_of_median (h : MedianGraph E) : ∃ d, Geo E d := by
  have ex : ∀ x y, ∃ n, Away E x y n := fun x y => least_exists (h.conn x y)
  have : ∃ d : V → V → Nat, ∀ x y, Away E x y (d x y) :=
    ⟨fun x y => Classical.choose (ex x y),fun x y => Classical.choose_spec (ex x y)⟩
  obtain ⟨d,hd⟩ := this
  have path : ∀ x y, Path E x (d x y) y := fun x y => (hd x y).1
  have le : ∀ {x y n}, Path E x n y → d x y ≤ n := fun {x y n} p => (hd x y).2 n p
  have away : ∀ {x y n}, Away E x y n → n = d x y := fun {x y _} g =>
    Nat.le_antisymm (g.2 _ (path x y)) (le g.1)
  have self : ∀ x, d x x = 0 := fun x => Nat.le_zero.mp (le (.stay x))
  have zero : ∀ x y, d x y = 0 → x = y := by
    intro x y e
    have p := path x y
    rw [e] at p
    cases p
    rfl
  have tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z => le ((path x y).join (path y z))
  have edge : ∀ x y, E x y ↔ d x y = 1 := by
    intro x y
    constructor
    · intro e
      have one := le (.go e (.stay y))
      have : d x y ≠ 0 := fun c => by
        have := zero x y c
        subst this
        exact h.loop x e
      omega
    · intro e
      have p := path x y
      rw [e] at p
      cases p with
      | go f q => cases q; exact f
  have on : ∀ {x m y}, On E x m y ↔ d x m + d m y = d x y := by
    intro x m y
    constructor
    · intro ⟨a,b,ha,hb,hc⟩
      have := away ha
      have := away hb
      have := away hc
      omega
    · intro e
      exact ⟨_,_,hd x m,hd m y,e ▸ hd x y⟩
  refine ⟨d,path,zero,self,fun x y => Nat.le_antisymm (le ((path y x).back h.symm))
    (le ((path x y).back h.symm)),tri,edge,?_,?_⟩
  · intro x y ne
    have p := path x y
    have t := fun z => tri x z y
    revert p
    generalize e : d x y = k
    intro p
    cases p with
    | stay => exact absurd rfl ne
    | @go _ z _ k f q =>
      have one := (edge x z).mp f
      have := le q
      have := t z
      exact ⟨z,one,by omega⟩
  · intro x y z
    obtain ⟨m,⟨p,q,r⟩,u⟩ := h.one x y z
    exact ⟨m,⟨on.mp p,on.mp q,on.mp r⟩,fun m' p q r => u m' (on.mpr p) (on.mpr q) (on.mpr r)⟩

/-! ## The two sides of an edge -/

/-- Every vertex is nearer to one end of an edge than to the other. -/
theorem split (G : Geo E d) (e : d a b = 1) (x : V) : d x a + 1 = d x b ∨ d x b + 1 = d x a := by
  obtain ⟨m,⟨h1,h2,h3⟩,_⟩ := G.one x a b
  have s := G.symm a b
  have : d a m = 0 ∨ d m b = 0 := by omega
  cases this with
  | inl k =>
    have := G.zero _ _ k
    subst this
    left; omega
  | inr k =>
    have := G.zero _ _ k
    subst this
    right; omega

/-- Each side of an edge holds all shortest paths between its vertices. -/
theorem convex (G : Geo E d) (e : d a b = 1) : ∀ n x y, d x y ≤ n → d x a + 1 = d x b →
    d y a + 1 = d y b → ∀ z, d x z + d z y = d x y → d z a + 1 = d z b := by
  intro n
  induction n with
  | zero =>
    intro x y le hx _ z hz
    have := G.zero x z (by omega)
    subst this; exact hx
  | succ n ih =>
    intro x y le hx hy z hz
    cases split G e z with
    | inl h => exact h
    | inr h =>
      exfalso
      have s := G.symm
      have t := G.tri
      have xz : x ≠ z := by intro c; subst c; omega
      have yz : y ≠ z := by intro c; subst c; omega
      obtain ⟨u,e1,f1⟩ := G.near x z xz
      obtain ⟨v,e2,f2⟩ := G.near y z yz
      have s1 := s z y
      have s2 := s v z
      have s3 := s y v
      have hu : d u b + 1 = d u a := by
        have t1 := t u z y
        have t2 := t x u y
        cases split G e u with
        | inl k => have := ih u y (by omega) k hy z (by omega); omega
        | inr k => exact k
      have hv : d v b + 1 = d v a := by
        have t1 := t x z v
        have t2 := t x v y
        cases split G e v with
        | inl k => have := ih x v (by omega) hx k z (by omega); omega
        | inr k => exact k
      obtain ⟨p,⟨p1,p2,p3⟩,_⟩ := G.one u v b
      obtain ⟨m,⟨m1,m2,m3⟩,_⟩ := G.one x y a
      obtain ⟨c,_,only⟩ := G.one x y b
      have len : d x y = d u v + 2 := by
        have t1 := t u z v
        have t2 := t x u y
        have t3 := t u v y
        omega
      have xb : d x b = d u b + 1 := by
        have t1 := t x u b
        have t2 := t u x a
        have s4 := s u x
        omega
      have yb : d y b = d v b + 1 := by
        have t1 := t y v b
        have t2 := t v y a
        omega
      have xp : d x p = d u p + 1 ∧ d p y = d p v + 1 := by
        have t1 := t x u p
        have t2 := t p v y
        have t3 := t x p y
        omega
      have s5 := s y p
      have s6 := s v p
      have P : p = c := only p (by omega) (by omega) (by omega)
      have mb := t m a b
      have Q : m = c := only m m1 (by have := t y m b; omega) (by have := t x m b; omega)
      have : p = m := P.trans Q.symm
      subst this
      have t1 := t u p a
      omega

/-- Two edges that cross in the same direction have the same sides. -/
theorem same_side (G : Geo E d) (e : d a b = 1) (f : d x y = 1) (hx : d x a + 1 = d x b)
    (hy : d y b + 1 = d y a) (w : V) : d w a + 1 = d w b ↔ d w x + 1 = d w y := by
  have e' := G.symm b a
  have f' := G.symm y x
  constructor
  · intro hw
    cases split G f w with
    | inl k => exact k
    | inr k =>
      have := convex G e _ w x (Nat.le_refl _) hw hx y (by omega)
      omega
  · intro hw
    cases split G e w with
    | inl k => exact k
    | inr k =>
      have := convex G (e'.trans e) _ w y (Nat.le_refl _) k hy x (by omega)
      omega

/-! ## One bar for each way to cut the graph -/

/-- A bar is a side of an edge that does not hold the base vertex `o`. -/
def Wall (d : V → V → Nat) (o : V) : Type u :=
  {h : V → Bool // ∃ a b, d a b = 1 ∧ d o b + 1 = d o a ∧ ∀ w, h w = true ↔ d w a + 1 = d w b}

theorem wall_cases (G : Geo E d) (i : Wall d o) (f : d x y = 1) (ne : i.1 x ≠ i.1 y) :
    (∀ w, i.1 w = true ↔ d w x + 1 = d w y) ∧ d o y + 1 = d o x ∨
    (∀ w, i.1 w = true ↔ d w y + 1 = d w x) ∧ d o x + 1 = d o y := by
  obtain ⟨h,a,b,e,ho,spec⟩ := i
  have ne : h x ≠ h y := ne
  have f' := G.symm y x
  have off : ∀ w, h w = false → d w b + 1 = d w a := fun w k =>
    (split G e w).resolve_left fun c => by rw [(spec w).mpr c] at k; cases k
  cases hx : h x with
  | true =>
    have hy : h y = false := by
      cases hy : h y with
      | false => rfl
      | true => exact absurd (hx.trans hy.symm) ne
    have same := same_side G e f ((spec x).mp hx) (off y hy)
    refine .inl ⟨fun w => (spec w).trans (same w),?_⟩
    exact (split G f o).resolve_left fun c => by have := (same o).mpr c; omega
  | false =>
    have hy : h y = true := by
      cases hy : h y with
      | true => rfl
      | false => exact absurd (hx.trans hy.symm) ne
    have same := same_side G e (f'.trans f) ((spec y).mp hy) (off x hx)
    refine .inr ⟨fun w => (spec w).trans (same w),?_⟩
    exact (split G (f'.trans f) o).resolve_left fun c => by have := (same o).mpr c; omega

/-- Exactly one bar tells the two ends of an edge apart. -/
theorem edge_wall (G : Geo E d) (o : V) (f : d x y = 1) :
    ∃ i : Wall d o, i.1 x ≠ i.1 y ∧ ∀ j : Wall d o, j.1 x ≠ j.1 y → j = i := by
  have f' := G.symm y x
  have sx := G.self x
  have sy := G.self y
  have make : ∀ {x y}, d x y = 1 → d y x = 1 → d x x = 0 → d y y = 0 → d o y + 1 = d o x →
      ∃ i : Wall d o, (∀ w, i.1 w = true ↔ d w x + 1 = d w y) ∧ i.1 x = true ∧ i.1 y = false := by
    intro x y f f' sx sy ho
    refine ⟨⟨fun w => decide (d w x + 1 = d w y),x,y,f,ho,fun w => decide_eq_true_iff _⟩,
      fun w => decide_eq_true_iff _,decide_eq_true (by omega),decide_eq_false (by omega)⟩
  have same : ∀ (i j : Wall d o) (P : V → Prop), (∀ w, i.1 w = true ↔ P w) →
      (∀ w, j.1 w = true ↔ P w) → j = i := fun i j P hi hj =>
    Subtype.ext (funext fun w => by rw [Bool.eq_iff_iff,hi w,hj w])
  cases split G f o with
  | inl k =>
    obtain ⟨i,hi,a,b⟩ := make (f'.trans f) f sy sx k
    refine ⟨i,by rw [a,b]; decide,fun j ne => ?_⟩
    cases wall_cases G j f ne with
    | inl c => have := c.2; omega
    | inr c => exact same i j _ hi c.1
  | inr k =>
    obtain ⟨i,hi,a,b⟩ := make f (f'.trans f) sx sy k
    refine ⟨i,by rw [a,b]; decide,fun j ne => ?_⟩
    cases wall_cases G j f ne with
    | inl c => exact same i j _ hi c.1
    | inr c => have := c.2; omega

/-- A bar that tells the ends of an edge apart puts every vertex with the nearer end. -/
theorem wall_side (G : Geo E d) (i : Wall d o) (f : d x y = 1) (ne : i.1 x ≠ i.1 y) {w : V}
    (hw : d w y + 1 = d w x) : i.1 w = i.1 y := by
  have f' := G.symm y x
  have sy := G.self y
  rw [Bool.eq_iff_iff]
  cases wall_cases G i f ne with
  | inl c => rw [c.1 w,c.1 y]; omega
  | inr c => rw [c.1 w,c.1 y]; omega

theorem wall_convex (G : Geo E d) (i : Wall d o) (h : i.1 x = i.1 y)
    (mid : d x m + d m y = d x y) : i.1 m = i.1 x := by
  obtain ⟨g,a,b,e,ho,spec⟩ := i
  have h : g x = g y := h
  show g m = g x
  have e' := G.symm b a
  have off : ∀ w, g w = false → d w b + 1 = d w a := fun w k =>
    (split G e w).resolve_left fun c => by rw [(spec w).mpr c] at k; cases k
  cases hx : g x with
  | true =>
    exact (spec m).mpr (convex G e _ x y (Nat.le_refl _) ((spec x).mp hx)
      ((spec y).mp (h.symm.trans hx)) m mid)
  | false =>
    have := convex G (e'.trans e) _ x y (Nat.le_refl _) (off x hx) (off y (h.symm.trans hx)) m mid
    cases hm : g m with
    | false => rfl
    | true => have := (spec m).mp hm; omega

/-- The pose of a vertex. A bar stands at 1 if the vertex lies on its side. -/
def pose (d : V → V → Nat) (o x : V) : Wall d o → Nat := fun i => if i.1 x = true then 1 else 0

theorem pose_eq {i : Wall d o} : pose d o x i = pose d o y i ↔ i.1 x = i.1 y := by
  unfold pose
  cases i.1 x <;> cases i.1 y <;> simp

theorem pose_le (i : Wall d o) : pose d o x i ≤ 1 := by unfold pose; split <;> omega

theorem nodup_list {α : Type u} (l : List α) : ∃ k : List α, k.Nodup ∧ ∀ a, a ∈ l → a ∈ k := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ h => h⟩
  | cons a l ih =>
    obtain ⟨k,nd,h⟩ := ih
    by_cases m : a ∈ k
    · refine ⟨k,nd,fun b hb => ?_⟩
      cases hb with
      | head => exact m
      | tail _ hb => exact h b hb
    · refine ⟨a :: k,List.nodup_cons.mpr ⟨m,nd⟩,fun b hb => ?_⟩
      cases hb with
      | head => exact List.mem_cons_self _ _
      | tail _ hb => exact List.mem_cons_of_mem _ (h b hb)

open Classical in
theorem walls_finite (verts : List V) (all : ∀ x, x ∈ verts) (d : V → V → Nat) (o : V) :
    ∃ bars : List (Wall d o), bars.Nodup ∧ ∀ i, i ∈ bars := by
  let l : List (Wall d o) := verts.bind fun a => verts.filterMap fun b =>
    if h : d a b = 1 ∧ d o b + 1 = d o a then
      some ⟨fun w => decide (d w a + 1 = d w b),a,b,h.1,h.2,fun w => decide_eq_true_iff _⟩
    else none
  have mem : ∀ i, i ∈ l := by
    intro ⟨h,a,b,e,ho,spec⟩
    refine List.mem_bind.mpr ⟨a,all a,List.mem_filterMap.mpr ⟨b,all b,?_⟩⟩
    rw [dif_pos ⟨e,ho⟩]
    exact congrArg some (Subtype.ext (funext fun w => by
      rw [Bool.eq_iff_iff,spec w]; exact decide_eq_true_iff _))
  obtain ⟨k,nd,h⟩ := nodup_list l
  exact ⟨k,nd,fun i => h i (mem i)⟩

/-- The graph is the graph of poses and steps of the machine, up to the names of the vertices. -/
def IsPoseGraph {I : Type u} (E : V → V → Prop) (M : Machine I) : Prop :=
  ∃ f : V → I → Nat, (∀ p, M.Legal p ↔ ∃ x, f x = p) ∧ (∀ x y, f x = f y → x = y) ∧
    ∀ x y, E x y ↔ ∃ i, Slide i (f x) (f y)

/-- Every finite median graph is the pose graph of a machine with two positions per bar and
corner contacts. -/
theorem machine_of_median (verts : List V) (all : ∀ x, x ∈ verts) (o : V) (h : MedianGraph E) :
    ∃ (I : Type u) (bars : List I) (L : List (Corner I)), bars.Nodup ∧ (∀ i, i ∈ bars) ∧
      Joined (corners (fun _ : I => 1) L).Legal ∧ IsPoseGraph E (corners (fun _ : I => 1) L) := by
  obtain ⟨d,G⟩ := geo_of_median h
  obtain ⟨bars,nd,every⟩ := walls_finite verts all d o
  let K : (Wall d o → Nat) → Prop := fun p => ∃ x, pose d o x = p
  have step : ∀ x y, E x y → ∃ i, Slide i (pose d o x) (pose d o y) := by
    intro x y e
    obtain ⟨i,ne,only⟩ := edge_wall G o ((G.edge x y).mp e)
    refine ⟨i,?_,fun j hj => ?_⟩
    · have a := pose_le (x := x) i
      have b := pose_le (x := y) i
      have c : pose d o x i ≠ pose d o y i := fun c => ne (pose_eq.mp c)
      omega
    · refine pose_eq.mpr (Classical.byContradiction fun k => hj (only j fun c => k c.symm))
  have run : ∀ {x n y}, Path E x n y → Run K (pose d o x) n (pose d o y) := by
    intro x n y p
    induction p with
    | stay x => exact .stop ⟨x,rfl⟩
    | @go x y z n e _ ih =>
      obtain ⟨i,s⟩ := step x y e
      exact .step ⟨x,rfl⟩ s ih
  have closed : Closed K := by
    intro _ _ _ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩
    subst hx; subst hy; subst hz
    obtain ⟨m,⟨p,q,r⟩,_⟩ := G.one x y z
    refine ⟨m,funext fun i => ?_⟩
    show pose d o m i = mid (pose d o x i) (pose d o y i) (pose d o z i)
    by_cases xy : i.1 x = i.1 y
    · rw [pose_eq.mpr (wall_convex G i xy p),pose_eq.mpr xy]
      unfold mid; omega
    · by_cases yz : i.1 y = i.1 z
      · rw [pose_eq.mpr (wall_convex G i yz q),pose_eq.mpr yz]
        unfold mid; omega
      · have xz : i.1 x = i.1 z := by
          cases hx : i.1 x <;> cases hy : i.1 y <;> cases hz : i.1 z <;> simp_all
        rw [pose_eq.mpr (wall_convex G i xz r),pose_eq.mpr xz]
        unfold mid; omega
  have joined : Joined K := by
    intro _ _ ⟨x,hx⟩ ⟨y,hy⟩
    subst hx; subst hy
    exact ⟨_,run (G.path x y)⟩
  have full : ∀ (i : Wall d o) v, v ≤ 1 → ∃ p q, K p ∧ K q ∧ p i ≤ v ∧ v ≤ q i := by
    intro i v hv
    obtain ⟨a,b,e,_,spec⟩ := i.2
    have e' := G.symm b a
    have sa := G.self a
    have sb := G.self b
    have ha : i.1 a = true := (spec a).mpr (by omega)
    have hb : i.1 b ≠ true := fun c => by have := (spec b).mp c; omega
    refine ⟨_,_,⟨b,rfl⟩,⟨a,rfl⟩,?_,?_⟩
    · show (if i.1 b = true then 1 else 0) ≤ v
      rw [if_neg hb]; exact Nat.zero_le _
    · show v ≤ (if i.1 a = true then 1 else 0)
      rw [if_pos ha]; exact hv
  obtain ⟨L,hL⟩ := corners_of_full every closed joined ⟨_,o,rfl⟩ (fun _ => 1)
    (fun p ⟨x,hx⟩ i => by subst hx; exact pose_le i) full
  have differ : ∀ x y, x ≠ y → ∃ z, ∃ i : Wall d o, d x z = 1 ∧ d z y + 1 = d x y ∧
      i.1 x ≠ i.1 z ∧ i.1 y = i.1 z := by
    intro x y ne
    obtain ⟨z,f,g⟩ := G.near x y ne
    obtain ⟨i,k,_⟩ := edge_wall G o f
    have s1 := G.symm y z
    have s2 := G.symm y x
    exact ⟨z,i,f,g,k,wall_side G i f k (by omega)⟩
  refine ⟨Wall d o,bars,L,nd,every,?_,pose d o,hL,?_,fun x y => ⟨step x y,?_⟩⟩
  · intro p q hp hq
    obtain ⟨n,a⟩ := joined p q ((hL p).mp hp) ((hL q).mp hq)
    exact ⟨n,a.mono fun p => (hL p).mpr⟩
  · intro x y e
    apply Classical.byContradiction
    intro ne
    obtain ⟨z,i,_,_,k,l⟩ := differ x y ne
    exact k ((pose_eq.mp (congrFun e i)).trans l)
  · intro ⟨i,s⟩
    have ne : x ≠ y := by
      intro c; subst c
      have := s.one
      omega
    have only : ∀ j : Wall d o, j.1 x ≠ j.1 y → j = i := fun j k =>
      Classical.byContradiction fun c => k (pose_eq.mp (s.rest j c).symm)
    obtain ⟨z,j,f,g,k,l⟩ := differ x y ne
    by_cases c : z = y
    · subst c; exact (G.edge x z).mpr f
    · obtain ⟨w,j',f',g',k',l'⟩ := differ z y c
      have t1 := G.tri x w y
      have t2 := G.tri x z w
      have s1 := G.symm w z
      have same : j'.1 x = j'.1 z :=
        wall_side G j' (s1.trans f') (fun e => k' e.symm) (by omega)
      have a : j = i := only j (by rw [l]; exact k)
      have b : j' = i := only j' (by rw [same,l']; exact k')
      rw [a,← b] at k
      exact absurd same k

/-- A finite graph is a median graph exactly when it is the pose graph of a machine on finitely
many bars with corner contacts whose legal poses are joined. -/
theorem pose_graphs (verts : List V) (all : ∀ x, x ∈ verts) (o : V) :
    MedianGraph E ↔ ∃ (I : Type u) (bars : List I) (M : Machine I), bars.Nodup ∧
      (∀ i, i ∈ bars) ∧ OnlyCorners M ∧ Joined M.Legal ∧ IsPoseGraph E M := by
  constructor
  · intro h
    obtain ⟨I,bars,L,nd,every,jo,g⟩ := machine_of_median verts all o h
    exact ⟨I,bars,_,nd,every,corners_only _ L,jo,g⟩
  · intro ⟨I,bars,M,nd,every,only,jo,f,legal,inj,adj⟩
    have leg : ∀ x, M.Legal (f x) := fun x => (legal _).mpr ⟨x,rfl⟩
    have to : ∀ {x n y}, Path E x n y → Run M.Legal (f x) n (f y) := by
      intro x n y p
      induction p with
      | stay x => exact .stop (leg x)
      | @go x y z n e _ ih =>
        obtain ⟨i,s⟩ := (adj x y).mp e
        exact .step (leg x) s ih
    have back : ∀ {p n q}, Run M.Legal p n q → ∀ x y, f x = p → f y = q → Path E x n y := by
      intro p n q a
      induction a with
      | stop _ =>
        intro x y hx hy
        have := inj x y (hx.trans hy.symm)
        subst this; exact .stay x
      | @step p q r i n _ s a ih =>
        intro x y hx hy
        obtain ⟨z,hz⟩ := (legal q).mp a.first
        exact .go ((adj x z).mpr ⟨i,by rw [hx,hz]; exact s⟩) (ih z y hz hy)
    have same : ∀ x y, (fun k => Path E x k y) = fun k => Run M.Legal (f x) k (f y) :=
      fun x y => funext fun k => propext ⟨to,fun a => back a x y rfl rfl⟩
    have on : ∀ {x m y}, On E x m y ↔ Amid M.Legal (f x) (f m) (f y) := by
      intro x m y
      unfold On Amid Away Far
      rw [same x m,same m y,same x y]
    have joined : ∀ x y, ∃ n, Run M.Legal (f x) n (f y) := fun x y => jo _ _ (leg x) (leg y)
    refine ⟨fun x y e => ?_,fun x e => ?_,fun x y => ?_,fun x y z => ?_⟩
    · obtain ⟨i,s⟩ := (adj x y).mp e
      exact (adj y x).mpr ⟨i,s.back⟩
    · obtain ⟨i,s⟩ := (adj x x).mp e
      have := s.one
      omega
    · obtain ⟨n,a⟩ := joined x y
      exact ⟨n,back a x y rfl rfl⟩
    · obtain ⟨_,a⟩ := joined x y
      obtain ⟨_,b⟩ := joined x z
      have g := median_graph nd every (median_legal only) a b
      obtain ⟨m,hm⟩ := (legal _).mp (median_legal only _ _ _ (leg x) (leg y) (leg z))
      rw [← hm] at g
      refine ⟨m,⟨on.mpr g.1.1,on.mpr g.1.2.1,on.mpr g.1.2.2⟩,fun m' p q r => ?_⟩
      exact inj _ _ (g.2 _ (on.mp p) (on.mp q) (on.mp r))

end

end MedianGraphs
