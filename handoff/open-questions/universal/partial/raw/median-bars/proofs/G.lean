-- WORK IN PROGRESS: unfiled backup copy, see the README of this handoff folder.
import MBB

namespace MedianBars

open PairGates CornerContacts

universe u v w x

/-! ## The converse and an example -/

section
variable {I : Type u} {bars : List I} {M : Machine I}

/-- The graph of legal poses and steps. -/
def stepping (M : Machine I) (x y : {p // M.Legal p}) : Prop := ∃ i, Slide i x.1 y.1

theorem path_run {x y : {p // M.Legal p}} {n : Nat} :
    Path (stepping M) x n y ↔ Run M.Legal x.1 n y.1 := by
  constructor
  · intro h
    induction h with
    | stop x => exact .stop x.2
    | @step x _ _ _ e _ ih => obtain ⟨i,s⟩ := e; exact .step x.2 s ih
  · intro h
    obtain ⟨p,hp⟩ := x
    obtain ⟨q,hq⟩ := y
    simp only at h
    induction h with
    | stop _ => exact .stop _
    | step _ s a ih => exact .step (y := ⟨_,a.first⟩) ⟨_,s⟩ (ih a.first hq)

theorem apart_far {x y : {p // M.Legal p}} {n : Nat} :
    Apart (stepping M) x y n ↔ Far M.Legal x.1 y.1 n := by
  have e : (fun k => Path (stepping M) x k y) = fun k => Run M.Legal x.1 k y.1 :=
    funext fun k => propext path_run
  unfold Apart Far
  rw [e]

/-- **The converse.** If all contacts are corners, the legal poses are joined by steps and every place
is used, then the graph of poses is a median graph and every pose stands at its exact distance. -/
theorem poses_median (nd : bars.Nodup) (every : ∀ i, i ∈ bars) (only : OnlyCorners M)
    (jo : Joined M.Legal) (used : ∀ i a, a ≤ M.top i → ∃ p, M.Legal p ∧ p i = a) :
    Shown (stepping M) (fun x => x.1) bars M.top ∧ IsMedian (stepping M) := by
  have cl := median_legal only
  refine ⟨⟨fun x ⟨i,s⟩ => ?_,fun x y => ?_,fun x i => x.2.low i,fun i a h => ?_⟩,fun x y z => ?_⟩
  · have := s.one; omega
  · obtain ⟨n,a⟩ := jo _ _ x.2 y.2
    exact apart_far.mpr ((far_iff nd every (helped_of_closed cl) a).mpr rfl)
  · obtain ⟨p,hp,e⟩ := used i a h
    exact ⟨⟨p,hp⟩,e⟩
  · obtain ⟨k,a⟩ := jo _ _ x.2 y.2
    obtain ⟨l,b⟩ := jo _ _ x.2 z.2
    obtain ⟨⟨u,v,w⟩,one⟩ := median_graph nd every cl a b
    have way : ∀ {x m y : {p // M.Legal p}},
        OnWay (stepping M) x m y ↔ Amid M.Legal x.1 m.1 y.1 := by
      intro x m y
      constructor <;> intro ⟨a,b,e,f,g⟩
      · exact ⟨a,b,apart_far.mp e,apart_far.mp f,apart_far.mp g⟩
      · exact ⟨a,b,apart_far.mpr e,apart_far.mpr f,apart_far.mpr g⟩
    refine ⟨⟨_,cl _ _ _ x.2 y.2 z.2⟩,⟨way.mpr u,way.mpr v,way.mpr w⟩,fun m a b c => ?_⟩
    exact Subtype.ext (one m.1 (way.mp a) (way.mp b) (way.mp c))

end

section

/-- Bar `true` has places 0, 1, 2 and bar `false` has places 0, 1. Bar `false` is at 1 only while
bar `true` is at 1. The poses are a star with three tips. -/
def starList : List (Corner Bool) :=
  [⟨true,false,⟨false,0⟩,⟨true,1⟩⟩,⟨true,false,⟨true,2⟩,⟨true,1⟩⟩]

def star : Machine Bool := corners (fun b => if b then 2 else 1) starList

theorem star_legal {a b : Nat} : star.Legal (duo b a) ↔ a ≤ 2 ∧ b ≤ 1 ∧ (b = 1 → a = 1) := by
  unfold star
  rw [corners_legal]
  constructor
  · intro ⟨low,h⟩
    have x := h ⟨true,false,⟨false,0⟩,⟨true,1⟩⟩ (by simp [starList]) (by decide)
    have y := h ⟨true,false,⟨true,2⟩,⟨true,1⟩⟩ (by simp [starList]) (by decide)
    have x : ¬(a ≤ 0 ∧ 1 ≤ b) := x
    have y : ¬(2 ≤ a ∧ 1 ≤ b) := y
    have p : a ≤ 2 := low true
    have q : b ≤ 1 := low false
    omega
  · intro ⟨p,q,r⟩
    refine ⟨fun i => by cases i; exact q; exact p,fun c m _ hit => ?_⟩
    simp only [starList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with m | m <;> subst m
    · have x : a ≤ 0 := hit.1
      have y : 1 ≤ b := hit.2
      omega
    · have x : 2 ≤ a := hit.1
      have y : 1 ≤ b := hit.2
      omega

/-- Both contacts of the star are essential. So its two bars have to cross. -/
theorem star_essential : ∀ c, c ∈ starList → Essential star.Legal [false,true] c := by
  have tip : ∀ a, (a = 0 ∨ a = 2) → star.Legal (duo 0 a) := fun a h =>
    star_legal.mpr ⟨by omega,by omega,by omega⟩
  have out : star.Legal (duo 1 1) := star_legal.mpr ⟨by omega,by omega,fun _ => rfl⟩
  intro c m
  refine ⟨?_,fun p lp => (corners_legal.mp lp).2 c m ?_,?_⟩
  all_goals
    simp only [starList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with m | m <;> subst m
  · decide
  · decide
  · decide
  · decide
  · exact ⟨duo 0 0,duo 1 1,⟨tip 0 (.inl rfl),Nat.le_refl 0⟩,⟨out,Nat.le_refl 1⟩,rfl⟩
  · exact ⟨duo 0 2,duo 1 1,⟨tip 2 (.inr rfl),Nat.le_refl 2⟩,⟨out,Nat.le_refl 1⟩,rfl⟩

theorem star_crosses (dir : Bool → Bool) :
    (∃ M : Machine Bool, (∀ p, M.Legal p ↔ star.Legal p) ∧ Crossing M dir) ↔
      dir true ≠ dir false := by
  refine (carried_iff dir (bars := [false,true]) (by decide) bool_every star_essential).trans ?_
  constructor
  · intro h; exact h _ (List.mem_cons_self _ _)
  · intro h c m
    simp only [starList,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at m
    rcases m with m | m <;> subst m <;> exact h

end

end MedianBars
