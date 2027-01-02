-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import MBA

namespace MedianBars

open PairGates CornerContacts

universe u v w x

section
variable {I : Type u} {A : (I → Nat) → Prop} {bars : List I}
variable {p q r a b : I → Nat} {i j l : I}

/-! ## From a median graph to bars -/

theorem total_one {f : I → Nat} {l : List I} (hi : i ∈ l) : f i ≤ total f l := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    simp only [total]
    cases hi with
    | head => omega
    | tail _ hi => have := ih hi; omega

theorem dist_of_slide (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : Slide i p q) :
    dist p q bars = 1 := by
  have s := dist_slide nd (every i) h q
  have z := dist_self q bars
  have o := h.one
  unfold gap at s
  omega

theorem slide_of_dist (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (h : dist p q bars = 1) :
    ∃ i, Slide i p q := by
  have : ∃ i, p i ≠ q i := by
    apply Classical.byContradiction
    intro none
    have e : p = q := funext fun i => Classical.byContradiction fun ne => none ⟨i,ne⟩
    rw [e,dist_self] at h
    omega
  obtain ⟨i,ne⟩ := this
  refine ⟨i,?_,fun j off => ?_⟩
  · have le : gap (p i) (q i) ≤ dist p q bars :=
      total_one (f := fun m => gap (p m) (q m)) (every i)
    unfold gap at le
    omega
  · apply Classical.byContradiction
    intro bad
    have := total_pair (f := fun m => gap (p m) (q m)) nd (every j) (every i) off
    have a := gap_pos ne
    have b := gap_pos (Ne.symm bad)
    unfold dist at h
    simp only at this
    omega

variable {G : Type w} {adj : G → G → Prop} {φ : G → I → Nat}

/-- A walk of exactly `n` edges. -/
inductive Path (adj : G → G → Prop) : G → Nat → G → Prop where
  | stop (x) : Path adj x 0 x
  | step {x y z n} : adj x y → Path adj y n z → Path adj x (n+1) z

/-- The least number of edges between two vertices. -/
def Apart (adj : G → G → Prop) (x y : G) (n : Nat) : Prop := Least (fun k => Path adj x k y) n

/-- The vertex `m` lies on a shortest walk from `x` to `y`. -/
def OnWay (adj : G → G → Prop) (x m y : G) : Prop :=
  ∃ a b, Apart adj x m a ∧ Apart adj m y b ∧ Apart adj x y (a+b)

/-- Exactly one vertex lies on shortest walks between each two of any three vertices. -/
def IsMedian (adj : G → G → Prop) : Prop := ∀ x y z, ∃ m,
  (OnWay adj x m y ∧ OnWay adj y m z ∧ OnWay adj x m z) ∧
  ∀ m', OnWay adj x m' y → OnWay adj y m' z → OnWay adj x m' z → m' = m

/-- A simple graph whose vertices are poses. The distance of two vertices is the sum of the
distances of the bars, and every place of every bar is used. -/
structure Shown (adj : G → G → Prop) (φ : G → I → Nat) (bars : List I) (top : I → Nat) : Prop where
  simple : ∀ x, ¬adj x x
  far : ∀ x y, Apart adj x y (dist (φ x) (φ y) bars)
  low : ∀ x i, φ x i ≤ top i
  used : ∀ i a, a ≤ top i → ∃ x, φ x i = a

theorem apart_same {x y : G} {m n : Nat} (h : Apart adj x y m) (k : Apart adj x y n) : m = n :=
  Nat.le_antisymm (h.2 _ k.1) (k.2 _ h.1)

theorem Shown.adj_iff {top : I → Nat} (sh : Shown adj φ bars top) (nd : bars.Nodup)
    (every : ∀ i, i ∈ bars) (x y : G) : adj x y ↔ ∃ i, Slide i (φ x) (φ y) := by
  constructor
  · intro h
    apply slide_of_dist nd every
    have one := (sh.far x y).2 1 (.step h (.stop y))
    have : dist (φ x) (φ y) bars ≠ 0 := by
      intro z
      have f := (sh.far x y).1
      rw [z] at f
      cases f
      exact sh.simple x h
    omega
  · intro ⟨i,h⟩
    have f := (sh.far x y).1
    rw [dist_of_slide nd every h] at f
    cases f with
    | step e t => cases t; exact e

theorem Shown.inj {top : I → Nat} (sh : Shown adj φ bars top) {x y : G} (e : φ x = φ y) :
    x = y := by
  have f := (sh.far x y).1
  rw [e,dist_self] at f
  cases f; rfl

theorem Shown.run {top : I → Nat} (sh : Shown adj φ bars top) (nd : bars.Nodup)
    (every : ∀ i, i ∈ bars) {x y : G} {n : Nat} (h : Path adj x n y) :
    Run (fun p => ∃ x, φ x = p) (φ x) n (φ y) := by
  induction h with
  | stop x => exact .stop ⟨x,rfl⟩
  | step e _ ih =>
    obtain ⟨i,s⟩ := (sh.adj_iff nd every _ _).mp e
    exact .step ⟨_,rfl⟩ s ih

theorem Shown.closed {top : I → Nat} (sh : Shown adj φ bars top) (every : ∀ i, i ∈ bars)
    (md : IsMedian adj) : Closed (fun p => ∃ x, φ x = p) := by
  intro p q r ⟨x,ex⟩ ⟨y,ey⟩ ⟨z,ez⟩
  subst ex ey ez
  obtain ⟨m,⟨a,b,c⟩,_⟩ := md x y z
  have way : ∀ {x y}, OnWay adj x m y → ∀ i, Btw (φ x i) (φ m i) (φ y i) := by
    intro x y ⟨k,l,hk,hl,hs⟩ i
    have e1 := apart_same hk (sh.far _ _)
    have e2 := apart_same hl (sh.far _ _)
    have e3 := apart_same hs (sh.far _ _)
    exact (dist_add (φ x) (φ m) (φ y) bars).2.mp (by omega) i (every i)
  refine ⟨m,funext fun i => ?_⟩
  have a := way a i
  have b := way b i
  have c := way c i
  show φ m i = mid (φ x i) (φ y i) (φ z i)
  unfold Btw at a b c
  unfold mid; omega

/-- **The builder.** Take a median graph whose vertices are written as poses at their exact
distances. Any list of corners that no vertex meets, with every essential corner among them, gives
bars whose legal poses are the vertices, once each, and whose steps are the edges. -/
theorem builder {top : I → Nat} (sh : Shown adj φ bars top) (md : IsMedian adj) (x₀ : G)
    (nd : bars.Nodup) (every : ∀ i, i ∈ bars) {L : List (Corner I)}
    (av : ∀ c, c ∈ L → ∀ x, ¬c.hits (φ x))
    (all : ∀ c, Essential (fun p => ∃ x, φ x = p) bars c →
      ∃ d, d ∈ L ∧ d.i ≠ d.j ∧ ∀ p, c.hits p → d.hits p) :
    (∀ r, (corners top L).Legal r ↔ ∃ x, φ x = r) ∧ (∀ x y, φ x = φ y → x = y) ∧
    ∀ x y, adj x y ↔ ∃ i, Slide i (φ x) (φ y) := by
  refine ⟨fun r => ?_,fun x y => sh.inj,sh.adj_iff nd every⟩
  refine essential_enough (sh.closed every md) ?_ nd every ⟨_,x₀,rfl⟩ ?_ ?_ ?_ all
  · intro p q ⟨x,ex⟩ ⟨y,ey⟩
    subst ex ey
    exact ⟨_,sh.run nd every (sh.far x y).1⟩
  · intro p ⟨x,ex⟩ i
    subst ex; exact sh.low x i
  · intro i a h
    obtain ⟨x,e⟩ := sh.used i a h
    exact ⟨_,⟨x,rfl⟩,e⟩
  · intro c m p ⟨x,ex⟩
    subst ex; exact av c m x

/-- Such a list exists as soon as there are two bars. -/
theorem builder_exists {top : I → Nat} (sh : Shown adj φ bars top) (md : IsMedian adj) (x₀ : G)
    (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (other : ∀ i : I, ∃ j, j ≠ i) :
    ∃ L : List (Corner I), ∀ r, (corners top L).Legal r ↔ ∃ x, φ x = r := by
  refine corners_of_closed every (sh.closed every md) ?_ ⟨_,x₀,rfl⟩ top ?_ other
  · intro p q ⟨x,ex⟩ ⟨y,ey⟩
    subst ex ey
    exact ⟨_,sh.run nd every (sh.far x y).1⟩
  · intro p ⟨x,ex⟩ i
    subst ex; exact sh.low x i

/-! ## Bars in given directions -/

/-- Two bars with the same direction never touch. -/
def Crossing {D : Type x} (M : Machine I) (dir : I → D) : Prop :=
  ∀ i j, i ≠ j → dir i = dir j → ∀ a b, a ≤ M.top i → b ≤ M.top j → M.ok i j a b

/-- **Bars without relays.** Let every corner of the list be essential. Some machine with rules on
pairs of bars, none between bars of one direction, has the same legal poses exactly when the two
bars of every corner have different directions. -/
theorem carried_iff {D : Type x} (dir : I → D) {top : I → Nat} {L : List (Corner I)}
    (nd : bars.Nodup) (every : ∀ i, i ∈ bars)
    (ess : ∀ c, c ∈ L → Essential (corners top L).Legal bars c) :
    (∃ M : Machine I, (∀ p, M.Legal p ↔ (corners top L).Legal p) ∧ Crossing M dir) ↔
      ∀ c, c ∈ L → dir c.i ≠ dir c.j := by
  constructor
  · intro ⟨M,same,cr⟩ c m e
    have eq : (corners top L).Legal = M.Legal := funext fun p => propext (same p).symm
    obtain ⟨a,b,ha,hb,bad⟩ := must_touch (M := M) nd every (eq ▸ ess c m)
    exact bad ⟨cr _ _ (ess c m).1 e a b ha hb,cr _ _ (Ne.symm (ess c m).1) e.symm b a hb ha⟩
  · intro h
    refine ⟨corners top L,fun p => Iff.rfl,?_⟩
    intro i j _ e a b _ _
    intro c m ei ej
    exact absurd (by rw [ei,ej]; exact e) (h c m)

end

end MedianBars
