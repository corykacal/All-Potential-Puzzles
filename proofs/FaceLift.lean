prelude
import Init

/-!
Distances between singleton faces under single membership flips.
No finiteness, enumeration, or decidable vertex equality is assumed.
A face system may omit higher cliques. It must contain every singleton
and every graph edge, and its legal faces must be nonempty cliques.
-/

namespace FaceLift

universe u

abbrev Face (V : Type u) := V → Prop

variable {V : Type u}

def one (u : V) : Face V := fun x => x = u

def pair (u v : V) : Face V := fun x => x = u ∨ x = v

def Clique (G : V → V → Prop) (A : Face V) : Prop :=
  (∃ x, A x) ∧ (∀ x y, A x → A y → x ≠ y → G x y)

/-- The only requirements connecting the graph to the legal faces. -/
structure Model (G : V → V → Prop) (legal : Face V → Prop) : Prop where
  vertices : ∀ u, legal (one u)
  edges : ∀ u v, G u v → u ≠ v ∧ legal (pair u v)
  cliques : ∀ A, legal A → Clique G A

variable {G : V → V → Prop} {legal : Face V → Prop}
variable {A B C : Face V} {u v x y : V} {n m a d : Nat}

/-- In particular the full family of nonempty cliques always works
for a loopless undirected graph. -/
theorem clique_model (simple : ∀ u v, G u v → u ≠ v)
    (sym : ∀ u v, G u v → G v u) : Model G (Clique G) := by
  constructor
  case vertices =>
    intro u
    refine ⟨⟨u,rfl⟩,?_⟩
    intro x y hx hy ne
    exact False.elim (ne (Eq.trans hx hy.symm))
  case edges =>
    intro u v e
    refine ⟨simple u v e,⟨u,Or.inl rfl⟩,?_⟩
    intro x y hx hy ne
    cases hx with
    | inl xu =>
      subst x
      cases hy with
      | inl yu => exact False.elim (ne yu.symm)
      | inr yv => subst y; exact e
    | inr xv =>
      subst x
      cases hy with
      | inl yu => subst y; exact sym u v e
      | inr yv => exact False.elim (ne yv.symm)
  case cliques => exact fun _ h => h

inductive Walk (G : V → V → Prop) : V → V → Nat → Prop where
  | stay (u) : Walk G u u 0
  | step {u v z n} : G u v → Walk G v z n → Walk G u z (n+1)

/-- Only x changes membership, from absent to present. -/
structure Adds (A B : Face V) (x : V) : Prop where
  fresh : ¬ A x
  members : ∀ y, B y ↔ y = x ∨ A y

theorem Adds.keeps (h : Adds A B x) (p : A y) : B y :=
  (h.members y).mpr (Or.inr p)

/-- Route legal A B a d counts a additions and d deletions. All
endpoints and intermediate sets have to be legal. -/
inductive Route (legal : Face V → Prop) : Face V → Face V → Nat → Nat → Prop where
  | stay {A} : legal A → Route legal A A 0 0
  | add {A B C x a d} : legal A → Adds A B x → Route legal B C a d →
      Route legal A C (a+1) d
  | del {A B C x a d} : legal A → Adds B A x → Route legal B C a d →
      Route legal A C a (d+1)

theorem Route.start (h : Route legal A B a d) : legal A := by
  cases h with
  | stay p => exact p
  | add p _ _ => exact p
  | del p _ _ => exact p

/-- Every original walk lifts by replacing each edge with one addition
of its destination and one deletion of its source. -/
theorem lift (M : Model G legal) (w : Walk G u v n) :
    Route legal (one u) (one v) n n := by
  induction w with
  | stay u => exact .stay (M.vertices u)
  | @step u y v k edge _ ih =>
    obtain ⟨ne,ok⟩ := M.edges _ _ edge
    have plus : Adds (one u) (pair u y) y :=
      ⟨fun h => ne (Eq.symm h), fun _ => or_comm⟩
    have minus : Adds (one y) (pair u y) u :=
      ⟨ne, fun _ => Iff.rfl⟩
    exact .add (M.vertices u) plus (.del ok minus ih)

/-- Every final member is reachable from some initial member using
at most one graph edge per addition. Deletions cost nothing here. -/
theorem by_additions (M : Model G legal) (h : Route legal A B a d)
    (endMember : B v) : ∃ u n, A u ∧ Walk G u v n ∧ n ≤ a := by
  induction h with
  | stay => exact ⟨v,0,endMember,.stay v,Nat.le_refl _⟩
  | @add A B C x k l ok plus tail ih =>
    obtain ⟨y,n,hy,path,le⟩ := ih endMember
    cases (plus.members y).mp hy with
    | inr old => exact ⟨y,n,old,path,Nat.le_succ_of_le le⟩
    | inl eq =>
      subst y
      obtain ⟨u,hu⟩ := (M.cliques A ok).1
      have ne : u ≠ x := fun eq => plus.fresh (eq ▸ hu)
      have edge := (M.cliques B tail.start).2 u x (plus.keeps hu) hy ne
      exact ⟨u,n+1,hu,.step edge path,Nat.succ_le_succ le⟩
  | del _ minus _ ih =>
    obtain ⟨u,n,hu,path,le⟩ := ih endMember
    exact ⟨u,n,minus.keeps hu,path,le⟩

/-- Dually, follow a chosen member until its deletion. Move the marker
to any survivor, which is adjacent in the old face. -/
theorem by_deletions (M : Model G legal) (h : Route legal A B a d)
    (startMember : A u) : ∃ v n, B v ∧ Walk G u v n ∧ n ≤ d := by
  induction h generalizing u with
  | stay => exact ⟨u,0,startMember,.stay u,Nat.le_refl _⟩
  | add _ plus _ ih => exact ih (plus.keeps startMember)
  | @del A B C x k l ok minus tail ih =>
    cases (minus.members u).mp startMember with
    | inr old =>
      obtain ⟨v,n,hv,path,le⟩ := ih old
      exact ⟨v,n,hv,path,Nat.le_succ_of_le le⟩
    | inl eq =>
      subst u
      obtain ⟨y,hy⟩ := (M.cliques B tail.start).1
      have ne : x ≠ y := fun eq => minus.fresh (eq.symm ▸ hy)
      have edge := (M.cliques A ok).2 x y startMember (minus.keeps hy) ne
      obtain ⟨v,n,hv,path,le⟩ := ih hy
      exact ⟨v,n+1,hv,.step edge path,Nat.succ_le_succ le⟩

theorem project (M : Model G legal) (h : Route legal (one u) (one v) a d) :
    ∃ n, Walk G u v n ∧ n ≤ a ∧ n ≤ d := by
  cases Nat.le_total a d with
  | inl le =>
    obtain ⟨x,n,hx,w,k⟩ := by_additions M h (v := v) rfl
    change x = u at hx
    subst x
    exact ⟨n,w,k,Nat.le_trans k le⟩
  | inr le =>
    obtain ⟨y,n,hy,w,k⟩ := by_deletions M h (u := u) rfl
    change y = v at hy
    subst y
    exact ⟨n,w,Nat.le_trans k le,k⟩

/-- Count all flips, with additions and deletions having equal unit price. -/
def Travel (legal : Face V → Prop) (u v : V) (N : Nat) : Prop :=
  ∃ a d, Route legal (one u) (one v) a d ∧ a + d = N

def Minimum (costs : Nat → Prop) (n : Nat) : Prop :=
  costs n ∧ ∀ k, costs k → n ≤ k

theorem twice (M : Model G legal) (w : Walk G u v n) :
    Travel legal u v (2*n) :=
  ⟨n,n,lift M w,by omega⟩

theorem halve (M : Model G legal) (p : Travel legal u v n) :
    ∃ m, Walk G u v m ∧ 2*m ≤ n := by
  obtain ⟨a,d,h,len⟩ := p
  obtain ⟨m,w,pa,pd⟩ := project M h
  exact ⟨m,w,by omega⟩

theorem connected (M : Model G legal) (u v : V) :
    (∃ n, Walk G u v n) ↔ (∃ N, Travel legal u v N) := by
  constructor
  · intro h
    obtain ⟨n,w⟩ := h
    exact ⟨_,twice M w⟩
  · intro h
    obtain ⟨N,p⟩ := h
    obtain ⟨m,w,_⟩ := halve M p
    exact ⟨m,w⟩

theorem budget (M : Model G legal) (u v : V) (B : Nat) :
    (∃ N, Travel legal u v N ∧ N ≤ B) ↔ ∃ n, Walk G u v n ∧ 2*n ≤ B := by
  constructor
  · intro h
    obtain ⟨N,p,cap⟩ := h
    obtain ⟨n,w,le⟩ := halve M p
    exact ⟨n,w,Nat.le_trans le cap⟩
  · intro h
    obtain ⟨n,w,cap⟩ := h
    exact ⟨_,twice M w,cap⟩

/-- This also rules out an odd minimum and handles the zero-length case. -/
theorem distance (M : Model G legal) (u v : V) (N : Nat) :
    Minimum (Travel legal u v) N ↔
      ∃ n, Minimum (Walk G u v) n ∧ N = 2*n := by
  constructor
  · intro best
    obtain ⟨n,w,low⟩ := halve M best.1
    have up := best.2 _ (twice M w)
    refine ⟨n,⟨w,?_⟩,Nat.le_antisymm up low⟩
    intro m other
    have b := best.2 _ (twice M other)
    omega
  · intro h
    obtain ⟨n,best,rfl⟩ := h
    refine ⟨twice M best.1,?_⟩
    intro N p
    obtain ⟨m,w,le⟩ := halve M p
    have b := best.2 m w
    omega

theorem counts (M : Model G legal) (path : Route legal (one u) (one v) a d)
    (best : Minimum (Walk G u v) n) (tight : a+d = 2*n) : a = n ∧ d = n := by
  obtain ⟨m,w,pa,pd⟩ := project M path
  have b := best.2 m w
  omega

end FaceLift
