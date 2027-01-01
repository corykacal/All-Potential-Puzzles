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

variable {b e : Nat}

theorem Walk.join {z : V} (p : Walk G u v n) (q : Walk G v z m) :
    Walk G u z (n+m) := by
  induction p with
  | stay => rw [Nat.zero_add]; exact q
  | step edge _ ih =>
    rw [Nat.succ_add]
    exact .step edge (ih q)

theorem Route.join (p : Route legal A B a d) (q : Route legal B C b e) :
    Route legal A C (a+b) (d+e) := by
  induction p with
  | stay => rw [Nat.zero_add,Nat.zero_add]; exact q
  | add ok plus _ ih =>
    rw [Nat.succ_add]
    exact .add ok plus (ih q)
  | del ok minus _ ih =>
    rw [Nat.succ_add]
    exact .del ok minus (ih q)

theorem bridge (M : Model G legal) (ok : legal A) (hx : A x) (hy : A y) :
    ∃ n, Walk G x y n ∧ n ≤ 1 := by
  by_cases eq : x = y
  · subst y; exact ⟨0,.stay _,Nat.zero_le _⟩
  · exact ⟨1,.step ((M.cliques _ ok).2 _ _ hx hy eq) (.stay y),Nat.le_refl _⟩

/-- Track a list of distinct marked members of the initial face.
If the last face is a singleton, some marked vertex reaches it in at
most d + 1 - marks.length graph steps. Each earlier deletion of another
marked member saves one step of the projected walk. -/
theorem savings (M : Model G legal) (h : Route legal A B a d)
    (last : ∀ x y, B x → B y → x = y)
    (marks : List V) (distinct : marks.Nodup) (nonempty : 0 < marks.length)
    (active : ∀ x ∈ marks, A x) :
    ∃ x y n, x ∈ marks ∧ B y ∧ Walk G x y n ∧ n + marks.length ≤ d + 1 := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  induction h generalizing marks with
  | stay =>
    cases marks with
    | nil => simp at nonempty
    | cons x xs =>
      have hx := active x (by simp)
      cases xs with
      | nil => exact ⟨x,x,0,by simp,hx,.stay x,Nat.le_refl _⟩
      | cons y ys =>
        have eq := last x y hx (active y (by simp))
        exact False.elim ((List.nodup_cons.mp distinct).1 (List.mem_cons.mpr (Or.inl eq)))
  | add _ plus _ ih =>
    exact ih last marks distinct nonempty (fun x hx => plus.keeps (active x hx))
  | @del A B C x k l ok minus tail ih =>
    by_cases short : marks.length ≤ 1
    · cases marks with
      | nil => simp at nonempty
      | cons z zs =>
        have hz := active z (by simp)
        obtain ⟨v,n,hv,w,le⟩ := by_deletions M (.del ok minus tail) hz
        exact ⟨z,v,n,by simp,hv,w,by omega⟩
    · have size : marks.length ≤ (marks.erase x).length + 1 := by
        by_cases member : x ∈ marks
        · rw [List.length_erase_of_mem member]; omega
        · rw [List.erase_of_not_mem member]; omega
      have alive : ∀ z ∈ marks.erase x, B z := by
        intro z hz
        have old := active z (List.mem_of_mem_erase hz)
        cases (minus.members z).mp old with
        | inl eq => subst z; exact False.elim (distinct.not_mem_erase hz)
        | inr h => exact h
      obtain ⟨z,v,n,hz,hv,w,le⟩ := ih last (marks.erase x) (distinct.erase x) (by omega) alive
      exact ⟨z,v,n,List.mem_of_mem_erase hz,hv,w,by omega⟩

/-- Any intermediate face on a shortest singleton route has at most two
members, expressed without a finiteness assumption on its ambient type. -/
theorem geodesic_size (M : Model G legal) (left : Route legal (one u) A a d)
    (right : Route legal A (one v) b e)
    (best : Minimum (Walk G u v) n) (tight : (a+b)+(d+e) = 2*n)
    (marks : List V) (distinct : marks.Nodup) (active : ∀ x ∈ marks, A x) :
    marks.length ≤ 2 := by
  by_cases nonempty : 0 < marks.length
  · have eq := (counts M (left.join right) best tight).2
    obtain ⟨z,i,hz,p,pi⟩ := by_deletions M left (u := u) rfl
    have last : ∀ x y, one v x → one v y → x = y :=
      fun _ _ hx hy => Eq.trans hx (Eq.symm hy)
    obtain ⟨x,y,j,hx,hy,q,qj⟩ := savings M right last marks distinct nonempty active
    change y = v at hy
    subst y
    obtain ⟨k,w,kw⟩ := bridge M right.start hz (active x hx)
    have low := best.2 _ ((p.join w).join q)
    omega
  · omega

theorem Route.finish (h : Route legal A B a d) : legal B := by
  induction h with
  | stay ok => exact ok
  | add _ _ _ ih => exact ih
  | del _ _ _ ih => exact ih

/-- A singleton and the incident graph edge obtained by inserting x. -/
def Incident (G : V → V → Prop) (A B : Face V) (x : V) : Prop :=
  ∃ y, G y x ∧ (∀ z, A z ↔ one y z) ∧ (∀ z, B z ↔ pair y x z)

theorem incident (M : Model G legal) (small : legal A) (large : legal B)
    (step : Adds A B x)
    (size : ∀ p : List V, p.Nodup → (∀ z ∈ p, B z) → p.length ≤ 2) :
    Incident G A B x := by
  obtain ⟨y,hy⟩ := (M.cliques A small).1
  have hx := (step.members x).mpr (Or.inl rfl)
  have yx : y ≠ x := fun eq => step.fresh (eq ▸ hy)
  have singleton : ∀ z, A z ↔ one y z := by
    intro z
    constructor
    · intro hz
      by_cases zy : z = y
      · exact zy
      · have zx : z ≠ x := fun eq => step.fresh (eq ▸ hz)
        have dist : [z,y,x].Nodup := by simp [zy,zx,yx]
        have active : ∀ u ∈ [z,y,x], B u := by
          intro u mem
          simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
          cases mem with
          | inl eq => subst u; exact step.keeps hz
          | inr either =>
            exact either.elim (fun eq => eq.symm ▸ step.keeps hy) (fun eq => eq.symm ▸ hx)
        have bad := size _ dist active
        simp at bad
    · intro eq
      change z = y at eq
      exact eq.symm ▸ hy
  refine ⟨y,(M.cliques B large).2 y x (step.keeps hy) hx yx,singleton,?_⟩
  intro z
  rw [step.members,singleton]
  exact or_comm

/-- At every cut around a single step of a shortest route, that step
joins a singleton and one incident edge. Larger faces cannot be visited. -/
theorem alternates (M : Model G legal) (left : Route legal (one u) A a d)
    (right : Route legal B (one v) b e) (step : Adds A B x ∨ Adds B A x)
    (best : Minimum (Walk G u v) n) (tight : (a+d)+1+(b+e) = 2*n) :
    Incident G A B x ∨ Incident G B A x := by
  cases step with
  | inl plus =>
    have more : Route legal A B 1 0 := .add left.finish plus (.stay right.start)
    exact Or.inl (incident M left.finish right.start plus
      (geodesic_size M (left.join more) right best (by omega)))
  | inr minus =>
    have less : Route legal A B 0 1 := .del left.finish minus (.stay right.start)
    exact Or.inr (incident M right.start left.finish minus
      (geodesic_size M left (less.join right) best (by omega)))

end FaceLift
