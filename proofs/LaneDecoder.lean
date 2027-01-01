/-!
Discrete lane decoder.

Every stroke crosses from the common left spine to one generator's
right connector, or returns along a branch of that same generator.
A right-to-left traversal uses the converse of the lane relation.
The geometry supplying this discrete description is an external step.

The decoder sees only stroke labels. It uses neither the positions of
followers nor a choice of how to pair up strokes. Equal-branch excursions
impose a local availability check and disappear from the decoded word.
-/

namespace LaneDecoder

abbrev Rules (A S : Type) := A → S → S → Prop

variable {A S : Type} {R : Rules A S} {x y z : S}

def FunctionLike (R : Rules A S) := ∀ a x y z, R a x y → R a x z → y = z
def Backward (R : Rules A S) := ∀ a x y z, R a x z → R a y z → x = y

structure PartialInjection (R : Rules A S) : Prop where
  forward : FunctionLike R
  backward : Backward R

inductive Branch
  | active
  | bypass
  deriving DecidableEq

inductive Sign
  | plus
  | minus
  deriving DecidableEq

open Branch Sign

structure Move (A : Type) where
  gen : A
  sign : Sign

structure Stroke (A : Type) where
  gen : A
  lane : Branch

structure Excursion (A : Type) where
  gen : A
  outward : Branch
  inward : Branch

def run (R : Rules A S) : List A → S → S → Prop
  | [], x, y => x = y
  | a::w, x, y => ∃ z, R a x z ∧ run R w z y

def signed (R : Rules A S) : Rules (Move A) S
  | ⟨a,plus⟩, x, y => R a x y
  | ⟨a,minus⟩, x, y => R a y x

def Walk (R : Rules A S) := run (signed R)

theorem signed_partial (h : PartialInjection R) : PartialInjection (signed R) := by
  constructor
  · rintro ⟨a,s⟩ x y z
    cases s
    · exact h.forward a x y z
    · exact h.backward a y z x
  · rintro ⟨a,s⟩ x y z
    cases s
    · exact h.backward a x y z
    · exact h.forward a z x y

theorem run_partial (h : PartialInjection R) : PartialInjection (run R) := by
  constructor
  · intro w
    induction w with
    | nil => exact fun x y z a b => Eq.trans (Eq.symm a) b
    | cons a w ih =>
      rintro x y z ⟨u,hu,ru⟩ ⟨v,hv,rv⟩
      have e := h.forward a x u v hu hv
      subst v
      exact ih u y z ru rv
  · intro w
    induction w with
    | nil => exact fun x y z a b => Eq.trans a (Eq.symm b)
    | cons a w ih =>
      rintro x y z ⟨u,hu,ru⟩ ⟨v,hv,rv⟩
      have e := ih u v z ru rv
      subst v
      exact h.backward a x y u hu hv

theorem walk_partial (h : PartialInjection R) : PartialInjection (Walk R) :=
  run_partial (signed_partial h)

/-- Both lanes are specified in the left-to-right direction. The
    bypass exists exactly on the range of the active lane. -/
def lane (R : Rules A S) (a : A) : Branch → S → S → Prop
  | active, x, y => R a x y
  | bypass, x, y => x = y ∧ ∃ u, R a u y

def crossing (R : Rules A S) (p : Excursion A) (x y : S) :=
  ∃ m, lane R p.gen p.outward x m ∧ lane R p.gen p.inward y m

/-- An exact table, retaining the domain tests on bounces. -/
def table (R : Rules A S) : Rules (Excursion A) S
  | ⟨a,active,active⟩, x, y => x = y ∧ ∃ u, R a x u
  | ⟨a,active,bypass⟩, x, y => R a x y
  | ⟨a,bypass,active⟩, x, y => R a y x
  | ⟨a,bypass,bypass⟩, x, y => x = y ∧ ∃ u, R a u x

theorem forward (R : Rules A S) (a : A) (x y : S) :
    crossing R ⟨a,active,bypass⟩ x y ↔ R a x y := by
  constructor
  · rintro ⟨u,h,e,_⟩
    exact Eq.symm e ▸ h
  exact fun h => ⟨y,h,rfl,x,h⟩

theorem reverse (R : Rules A S) (a : A) (x y : S) :
    crossing R ⟨a,bypass,active⟩ x y ↔ R a y x := by
  constructor
  · rintro ⟨u,⟨e,_⟩,h⟩
    exact Eq.symm e ▸ h
  exact fun h => ⟨x,⟨rfl,y,h⟩,h⟩

theorem crossing_iff (h : Backward R) (p : Excursion A) (x y : S) :
    crossing R p x y ↔ table R p x y := by
  obtain ⟨a,b,c⟩ := p
  cases b <;> cases c
  · constructor
    · rintro ⟨u,l,r⟩
      exact ⟨h a x y u l r,u,l⟩
    · rintro ⟨rfl,u,r⟩
      exact ⟨u,r,r⟩
  · exact forward R a x y
  · exact reverse R a x y
  · simp only [crossing,lane,table]
    constructor
    · rintro ⟨u,⟨rfl,r⟩,e,_⟩
      exact ⟨e.symm,r⟩
    · rintro ⟨rfl,r⟩
      exact ⟨x,⟨rfl,r⟩,rfl,r⟩

inductive Port (A : Type)
  | spine
  | connector (a : A)

open Port

/-- A stroke-by-stroke semantics. The present port determines which
    direction is available. Only the common spine is a valid finish. -/
def travel (R : Rules A S) : List (Stroke A) → Port A → S → S → Prop
  | [], spine, x, y => x = y
  | [], connector _, _, _ => False
  | s::w, spine, x, y =>
      ∃ u, lane R s.gen s.lane x u ∧ travel R w (connector s.gen) u y
  | s::w, connector a, x, y =>
      s.gen = a ∧ ∃ u, lane R a s.lane u x ∧ travel R w spine u y

def Path (R : Rules A S) (w : List (Stroke A)) := travel R w spine

theorem two_strokes (R : Rules A S) (s t : Stroke A) (w : List (Stroke A)) (x y : S) :
    Path R (s::t::w) x y ↔ t.gen = s.gen ∧
      ∃ v, crossing R ⟨s.gen,s.lane,t.lane⟩ x v ∧ Path R w v y := by
  constructor
  · rintro ⟨u,l,eq,v,r,tail⟩
    exact ⟨eq,v,⟨u,l,r⟩,tail⟩
  rintro ⟨eq,v,⟨u,l,r⟩,tail⟩
  exact ⟨u,l,eq,v,r,tail⟩

def strokes : List (Excursion A) → List (Stroke A)
  | [] => []
  | p::ps => ⟨p.gen,p.outward⟩::⟨p.gen,p.inward⟩::strokes ps

/-- A total parser. On malformed lists the final unmatched stroke
    is skipped and only the first generator of each pair is recorded.
    The round-trip test below detects exactly these syntax failures. -/
def pairs : List (Stroke A) → List (Excursion A)
  | [] => []
  | [_] => []
  | s::t::w => ⟨s.gen,s.lane,t.lane⟩ :: pairs w

theorem pairs_strokes (ps : List (Excursion A)) : pairs (strokes ps) = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [strokes,pairs,ih]

theorem grouped (R : Rules A S) (ps : List (Excursion A)) (x y : S) :
    Path R (strokes ps) x y ↔ run (crossing R) ps x y := by
  induction ps generalizing x with
  | nil => exact Iff.rfl
  | cons p ps ih =>
    rw [strokes,two_strokes]
    simp only [ih,run,true_and]

theorem balanced (R : Rules A S) :
    ∀ (w : List (Stroke A)) (x y : S), Path R w x y → strokes (pairs w) = w
  | [], _, _, _ => rfl
  | [_], _, _, ⟨_,_,bad⟩ => False.elim bad
  | s::t::w, x, y, h => by
    obtain ⟨eq,v,_,tail⟩ := (two_strokes R s t w x y).mp h
    have same : (⟨s.gen,t.lane⟩ : Stroke A) = t := by rw [← eq]
    simp only [pairs,strokes,balanced R w v y tail,same]

theorem parse_iff (R : Rules A S) (w : List (Stroke A)) (x y : S) :
    Path R w x y ↔ strokes (pairs w) = w ∧ run (crossing R) (pairs w) x y := by
  constructor
  · intro h
    have eq := balanced R w x y h
    exact ⟨eq,(grouped _ _ _ _).mp (by rw [eq]; exact h)⟩
  rintro ⟨eq,h⟩
  have done := (grouped _ _ _ _).mpr h
  rw [eq] at done
  exact done

theorem parse_table (h : Backward R) (w : List (Stroke A)) (x y : S) :
    Path R w x y ↔ strokes (pairs w) = w ∧ run (table R) (pairs w) x y := by
  have eq : crossing R = table R := by
    funext p a b
    exact propext (crossing_iff h p a b)
  rw [parse_iff,eq]

def emit : List (Excursion A) → List (Move A)
  | [] => []
  | ⟨a,active,bypass⟩::ps => ⟨a,plus⟩::emit ps
  | ⟨a,bypass,active⟩::ps => ⟨a,minus⟩::emit ps
  | ⟨_,active,active⟩::ps => emit ps
  | ⟨_,bypass,bypass⟩::ps => emit ps

def decode (w : List (Stroke A)) := emit (pairs w)

theorem project_pairs (R : Rules A S) (ps : List (Excursion A)) (x y : S)
    (legal : run (table R) ps x y) : Walk R (emit ps) x y := by
  induction ps generalizing x with
  | nil => exact legal
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := p
    obtain ⟨v,h,rest⟩ := legal
    have tail := ih v rest
    cases b <;> cases c
    · exact (h.1 : x = v).symm ▸ tail
    · exact ⟨v,h,tail⟩
    · exact ⟨v,h,tail⟩
    · exact (h.1 : x = v).symm ▸ tail

def Sound (R : Rules A S) :=
  ∀ w x y, Path R w x y → Walk R (decode w) x y

theorem project (h : Backward R) : Sound R :=
  fun w x y legal => project_pairs R (pairs w) x y ((parse_table h _ _ _).mp legal).2

/-- The exact assumption needed for erasing every bounce. A merged
    pair of sources lets an active lane out and back change state. -/
theorem sound_iff (R : Rules A S) : Sound R ↔ Backward R := by
  refine ⟨?_,project⟩
  intro sound a x y z u v
  let w : List (Stroke A) := [⟨a,active⟩,⟨a,active⟩]
  have route : Path R w x y := ⟨z,u,rfl,y,v,rfl⟩
  exact sound w x y route

def expand : Move A → Excursion A
  | ⟨a,plus⟩ => ⟨a,active,bypass⟩
  | ⟨a,minus⟩ => ⟨a,bypass,active⟩

def encode (u : List (Move A)) := strokes (u.map expand)

theorem decode_encode (u : List (Move A)) : decode (encode u) = u := by
  rw [decode,encode,pairs_strokes]
  induction u with
  | nil => rfl
  | cons m u ih =>
    obtain ⟨a,s⟩ := m
    cases s <;> simp only [List.map_cons,expand,emit,ih]

theorem expanded (R : Rules A S) (m : Move A) (x y : S) :
    crossing R (expand m) x y ↔ signed R m x y := by
  obtain ⟨a,s⟩ := m
  cases s
  · exact forward R a x y
  · exact reverse R a x y

theorem encode_iff (R : Rules A S) (u : List (Move A)) (x y : S) :
    Path R (encode u) x y ↔ Walk R u x y := by
  rw [encode,grouped,Walk]
  induction u generalizing x with
  | nil => exact Iff.rfl
  | cons m u ih =>
    simp only [List.map_cons,run,expanded,ih]

theorem path_partial (h : PartialInjection R) : PartialInjection (Path R) := by
  have proj := project h.backward
  have det := walk_partial h
  exact ⟨fun w a b c p q => det.forward _ a b c (proj w a b p) (proj w a c q),
    fun w a b c p q => det.backward _ a b c (proj w a c p) (proj w b c q)⟩

/-! Exact accounting. Outward and inward costs may differ. Natural
    values also cover nonnegative rational readings on a common scale. -/

structure Fees (A : Type) where
  outward : Stroke A → Nat
  inward : Stroke A → Nat

def total {X : Type} (f : X → Nat) : List X → Nat
  | [] => 0
  | x::xs => f x + total f xs

def price (f : Fees A) (p : Excursion A) :=
  f.outward ⟨p.gen,p.outward⟩ + f.inward ⟨p.gen,p.inward⟩

def travelCost (f : Fees A) : List (Stroke A) → Nat
  | [] => 0
  | [s] => f.outward s
  | s::t::w => f.outward s + f.inward t + travelCost f w

def wordCost (f : Fees A) := total (fun m : Move A => price f (expand m))

def bounces (ps : List (Excursion A)) :=
  ps.filter (fun p => decide (p.outward = p.inward))

theorem strokes_cost (f : Fees A) (ps : List (Excursion A)) :
    travelCost f (strokes ps) = total (price f) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [strokes,travelCost,ih,total]; rfl

theorem cost_split (f : Fees A) (ps : List (Excursion A)) :
    total (price f) ps = wordCost f (emit ps) + total (price f) (bounces ps) := by
  unfold wordCost bounces
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := p
    cases b <;> cases c <;>
      simp [emit,expand,List.filter_cons,total,ih,Nat.add_assoc,Nat.add_left_comm,
        Nat.add_comm]

theorem accounting (f : Fees A) {w : List (Stroke A)} (balanced : strokes (pairs w) = w) :
    travelCost f w = wordCost f (decode w) + total (price f) (bounces (pairs w)) := by
  exact (congrArg (travelCost f) balanced.symm).trans
    ((strokes_cost f _).trans (cost_split f _))

theorem decode_cost (f : Fees A) {w : List (Stroke A)} (ok : strokes (pairs w) = w) :
    wordCost f (decode w) ≤ travelCost f w := by
  rw [accounting f ok]
  omega

theorem encode_cost (f : Fees A) (u : List (Move A)) :
    travelCost f (encode u) = wordCost f u := by
  rw [encode,strokes_cost,wordCost]
  induction u with
  | nil => rfl
  | cons m u ih => rw [List.map_cons,total,ih,total]

theorem strokes_length (ps : List (Excursion A)) :
    (strokes ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [strokes,List.length_cons]; omega

theorem encode_length (u : List (Move A)) : (encode u).length = 2*u.length := by
  rw [encode,strokes_length,List.length_map]

theorem length_split (ps : List (Excursion A)) :
    ps.length = (emit ps).length + (bounces ps).length := by
  unfold bounces
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := p
    cases b <;> cases c <;> simp [emit,List.filter_cons] <;> omega

theorem exact_length {w : List (Stroke A)} (ok : strokes (pairs w) = w) :
    w.length = 2*(decode w).length + 2*(bounces (pairs w)).length := by
  have h := strokes_length (pairs w)
  rw [ok] at h
  have := length_split (pairs w)
  unfold decode
  omega

theorem decode_length {w : List (Stroke A)} (ok : strokes (pairs w) = w) :
    2*(decode w).length ≤ w.length := by
  have := exact_length ok
  omega

/-! Budget transfer and optimal scripts. -/

variable {J : Type}

def Fits (fees : J → Fees A) (bound : J → Nat) (w : List (Stroke A)) :=
  ∀ j, travelCost (fees j) w ≤ bound j

def Within (fees : J → Fees A) (bound : J → Nat) (u : List (Move A)) :=
  ∀ j, wordCost (fees j) u ≤ bound j

theorem budgets (h : Backward R) (x y : S) (fees : J → Fees A) (bound : J → Nat) :
    (∃ w, Path R w x y ∧ Fits fees bound w) ↔
      ∃ u, Walk R u x y ∧ Within fees bound u := by
  constructor
  · rintro ⟨w,route,ok⟩
    have parsed := balanced _ _ _ _ route
    exact ⟨decode w,project h w x y route,
      fun j => Nat.le_trans (decode_cost _ parsed) (ok j)⟩
  rintro ⟨u,walk,ok⟩
  exact ⟨encode u,(encode_iff _ _ _ _).mpr walk,fun j => by rw [encode_cost]; exact ok j⟩

theorem length_budget (h : Backward R) (x y : S) (bound : Nat) :
    (∃ w, Path R w x y ∧ w.length ≤ bound) ↔
      ∃ u, Walk R u x y ∧ 2*u.length ≤ bound := by
  constructor
  · rintro ⟨w,route,ok⟩
    have parsed := balanced _ _ _ _ route
    exact ⟨decode w,project h w x y route,Nat.le_trans (decode_length parsed) ok⟩
  rintro ⟨u,walk,ok⟩
  exact ⟨encode u,(encode_iff _ _ _ _).mpr walk,by rw [encode_length]; exact ok⟩

theorem no_bounces (ps : List (Excursion A)) (empty : bounces ps = []) :
    (emit ps).map expand = ps := by
  unfold bounces at empty
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b,c⟩ := p
    cases b <;> cases c <;> simp [List.filter_cons] at empty ih <;>
      simp only [emit,List.map_cons,expand,ih empty]

def Shortest {X : Type} (P : Rules (List X) S) (x y : S) (u : List X) :=
  P u x y ∧ ∀ v, P v x y → u.length ≤ v.length

theorem encode_shortest (h : Backward R) (x y : S) (u : List (Move A)) :
    Shortest (Path R) x y (encode u) ↔ Shortest (Walk R) x y u := by
  constructor
  · rintro ⟨route,minimal⟩
    refine ⟨(encode_iff _ _ _ _).mp route,?_⟩
    intro v ok
    have le := minimal (encode v) ((encode_iff _ _ _ _).mpr ok)
    rw [encode_length,encode_length] at le
    omega
  rintro ⟨walk,minimal⟩
  refine ⟨(encode_iff _ _ _ _).mpr walk,?_⟩
  intro w route
  have le := minimal _ (project h w x y route)
  have := decode_length (balanced _ _ _ _ route)
  rw [encode_length]
  omega

/-- The encoding and decoding are mutually inverse on shortest
    scripts, so the two models also agree on their multiplicities. -/
theorem shortest_iff (h : Backward R) (x y : S) (w : List (Stroke A)) :
    Shortest (Path R) x y w ↔
      encode (decode w) = w ∧ Shortest (Walk R) x y (decode w) := by
  constructor
  · intro best
    have eq := balanced _ _ _ _ best.1
    have count := exact_length eq
    have valid := project h w x y best.1
    have le := best.2 _ ((encode_iff _ _ _ _).mpr valid)
    rw [encode_length] at le
    have empty : bounces (pairs w) = [] := List.length_eq_zero.mp (by omega)
    have canonical : encode (decode w) = w := by
      rw [encode,decode,no_bounces _ empty,eq]
    exact ⟨canonical,(encode_shortest h x y _).mp (by rw [canonical]; exact best)⟩
  rintro ⟨eq,best⟩
  have shortest := (encode_shortest h x y _).mpr best
  rw [eq] at shortest
  exact shortest

/-! Synchronized followers. Each follower may have its own state type.
    They use a common alphabet, a common word and a common branch
    selection. Their states are otherwise independent. -/

variable {I : Type} {T : I → Type}

abbrev Family (A : Type) (T : I → Type) := ∀ i, Rules A (T i)
abbrev Positions (T : I → Type) := ∀ i, T i

def parallel (rs : Family A T) : Rules A (Positions T) :=
  fun a x y => ∀ i, rs i a (x i) (y i)

variable (rs : Family A T)

theorem parallel_backward (h : ∀ i, Backward (rs i)) : Backward (parallel rs) :=
  fun a _ _ _ l r => funext fun i => h i a _ _ _ (l i) (r i)

theorem parallel_partial (h : ∀ i, PartialInjection (rs i)) :
    PartialInjection (parallel rs) :=
  ⟨fun a _ _ _ l r => funext fun i => (h i).forward a _ _ _ (l i) (r i),
    parallel_backward rs (fun i => (h i).backward)⟩

theorem parallel_run (u : List A) (x y : Positions T) :
    run (parallel rs) u x y ↔ ∀ i, run (rs i) u (x i) (y i) := by
  induction u generalizing x with
  | nil => exact ⟨fun eq i => congrFun eq i,fun eq => funext eq⟩
  | cons a u ih =>
    constructor
    · rintro ⟨z,edge,rest⟩ i
      exact ⟨z i,edge i,(ih z).mp rest i⟩
    intro all
    have each : ∀ i, ∃ z, rs i a (x i) z ∧ run (rs i) u z (y i) := all
    obtain ⟨z,ok⟩ := Classical.skolem.mp each
    exact ⟨z,fun i => (ok i).1,(ih z).mpr fun i => (ok i).2⟩

theorem parallel_walk (u : List (Move A)) (x y : Positions T) :
    Walk (parallel rs) u x y ↔ ∀ i, Walk (rs i) u (x i) (y i) := by
  have eq : signed (parallel rs) = parallel (fun i => signed (rs i)) := by
    funext m x y
    obtain ⟨a,s⟩ := m
    cases s <;> rfl
  rw [Walk,eq,parallel_run]
  exact Iff.rfl

theorem parallel_lane (a : A) (b : Branch) (x y : Positions T) :
    lane (parallel rs) a b x y ↔ ∀ i, lane (rs i) a b (x i) (y i) := by
  cases b with
  | active => exact Iff.rfl
  | bypass =>
    constructor
    · rintro ⟨eq,u,ok⟩ i
      exact ⟨congrFun eq i,u i,ok i⟩
    intro each
    have all : ∀ i, ∃ u, rs i a u (y i) := fun i => (each i).2
    exact ⟨funext (fun i => (each i).1),Classical.skolem.mp all⟩

theorem parallel_crossing :
    crossing (parallel rs) = parallel (fun i => crossing (rs i)) := by
  funext p x y
  apply propext
  constructor
  · rintro ⟨m,out,back⟩ i
    exact ⟨m i,(parallel_lane rs _ _ _ _).mp out i,(parallel_lane rs _ _ _ _).mp back i⟩
  intro all
  have each : ∀ i, ∃ m, lane (rs i) p.gen p.outward (x i) m ∧
      lane (rs i) p.gen p.inward (y i) m := all
  obtain ⟨m,ok⟩ := Classical.skolem.mp each
  exact ⟨m,(parallel_lane rs _ _ _ _).mpr (fun i => (ok i).1),
    (parallel_lane rs _ _ _ _).mpr (fun i => (ok i).2)⟩

/-- The spine condition persists even for an empty family. -/
theorem parallel_path (w : List (Stroke A)) (x y : Positions T) :
    Path (parallel rs) w x y ↔
      strokes (pairs w) = w ∧ ∀ i, Path (rs i) w (x i) (y i) := by
  rw [parse_iff,parallel_crossing,parallel_run]
  constructor
  · rintro ⟨eq,h⟩
    exact ⟨eq,fun i => (parse_iff _ _ _ _).mpr ⟨eq,h i⟩⟩
  rintro ⟨eq,h⟩
  exact ⟨eq,fun i => ((parse_iff _ _ _ _).mp (h i)).2⟩

theorem synchronized [Nonempty I] (w : List (Stroke A)) (x y : Positions T) :
    Path (parallel rs) w x y ↔ ∀ i, Path (rs i) w (x i) (y i) := by
  rw [parallel_path]
  obtain ⟨i⟩ := ‹Nonempty I›
  exact ⟨And.right,fun h => ⟨balanced _ _ _ _ (h i),h⟩⟩

theorem common_decode (h : ∀ i, Backward (rs i)) (w : List (Stroke A))
    (x y : Positions T) (route : ∀ i, Path (rs i) w (x i) (y i)) :
    ∀ i, Walk (rs i) (decode w) (x i) (y i) :=
  fun i => project (h i) _ _ _ (route i)

theorem common_lift (u : List (Move A)) (x y : Positions T) :
    Path (parallel rs) (encode u) x y ↔ ∀ i, Walk (rs i) u (x i) (y i) := by
  rw [encode_iff,parallel_walk]

theorem common_budgets (h : ∀ i, Backward (rs i)) (x y : Positions T)
    (fees : J → Fees A) (bound : J → Nat) :
    (∃ w, strokes (pairs w) = w ∧ (∀ i, Path (rs i) w (x i) (y i)) ∧ Fits fees bound w) ↔
    (∃ u, (∀ i, Walk (rs i) u (x i) (y i)) ∧ Within fees bound u) := by
  simpa only [parallel_path,parallel_walk,and_assoc] using
    budgets (parallel_backward rs h) x y fees bound

theorem common_length (h : ∀ i, Backward (rs i)) (x y : Positions T) (bound : Nat) :
    (∃ w, strokes (pairs w) = w ∧ (∀ i, Path (rs i) w (x i) (y i)) ∧ w.length ≤ bound) ↔
    (∃ u, (∀ i, Walk (rs i) u (x i) (y i)) ∧ 2*u.length ≤ bound) := by
  simpa only [parallel_path,parallel_walk,and_assoc] using
    length_budget (parallel_backward rs h) x y bound

/-! Clearance arithmetic on a common integer scale. A shortest word
    of length d has a suffix from each of d+1 different states. It
    suffices to list states reaching the goal in at most d steps. -/

theorem suffix_bound (R : Rules A S) (x y : S) (w : List A)
    (best : Shortest (run R) x y w) (states : List S)
    (listed : ∀ z v, run R v z y → v.length ≤ w.length → z ∈ states) :
    w.length < states.length := by
  letI : DecidableEq S := Classical.typeDecidableEq S
  induction w generalizing x states with
  | nil =>
    have mem := listed x [] best.1 (Nat.le_refl _)
    cases states
    · cases mem
    · simp
  | cons a w ih =>
    obtain ⟨⟨z,edge,tail⟩,minimal⟩ := best
    have short : Shortest (run R) z y w := by
      refine ⟨tail,?_⟩
      intro v ok
      have := minimal (a::v) ⟨z,edge,ok⟩
      simpa using this
    have smaller : ∀ b v, run R v b y → v.length ≤ w.length → b ∈ states.erase x := by
      intro b v route le
      have ne : b ≠ x := by
        rintro rfl
        have := minimal v route
        simp only [List.length_cons] at this
        omega
      exact (List.mem_erase_of_ne ne).mpr (listed b v route (by simp; omega))
    have lt := ih z short _ smaller
    have mem := listed x (a::w) ⟨z,edge,tail⟩ (Nat.le_refl _)
    rw [List.length_erase_of_mem mem] at lt
    rw [List.length_cons]
    omega

/-- The cost intervals distinguish all lengths through d as soon as
    the cumulative two-end loss 2ηd is smaller than one stroke L.
    This is the ceiling characterization, phrased without division. -/
theorem threshold {L η d V : Nat} (margin : 2*η*d < L)
    (lo : 2*(L-2*η)*d ≤ V) (hi : V ≤ 2*L*d) (m : Nat) :
    V ≤ 2*L*m ↔ d ≤ m := by
  constructor
  · intro le
    by_cases small : d ≤ m
    · exact small
    have step := Nat.mul_le_mul_left L (show m + 1 ≤ d from by omega)
    rw [Nat.mul_succ] at step
    have width := Nat.mul_le_mul_right d (show L ≤ L-2*η + 2*η from by omega)
    rw [Nat.add_mul] at width
    rw [Nat.mul_assoc] at lo le
    omega
  exact fun le => Nat.le_trans hi (Nat.mul_le_mul_left _ le)

theorem recover_length (R : Rules A S) (x y : S) (u : List (Move A))
    (best : Shortest (Walk R) x y u) (states : List S) (all : ∀ z, z ∈ states)
    {L η V : Nat} (margin : 2*η*states.length ≤ L) (positive : 0 < L)
    (lo : 2*(L-2*η)*u.length ≤ V) (hi : V ≤ 2*L*u.length) (m : Nat) :
    V ≤ 2*L*m ↔ u.length ≤ m := by
  have lt := suffix_bound (signed R) x y u best states (fun z _ _ _ => all z)
  have strict : 2*η*u.length < L := by
    by_cases h : η = 0
    · simpa [h] using positive
    have := Nat.mul_lt_mul_of_pos_left lt (show 0 < 2*η from by omega)
    omega
  exact threshold strict lo hi m

/-- Sharp for the interval estimate, without assuming the end values
    are attained in a physical configuration space. -/
theorem threshold_iff (L η d : Nat) (width : 2*η ≤ L) (positive : 0 < L) :
    (∀ V, 2*(L-2*η)*d ≤ V → V ≤ 2*L*d →
      ∀ m, V ≤ 2*L*m ↔ d ≤ m) ↔ 2*η*d < L := by
  constructor
  · intro recover
    cases d with
    | zero => simpa using positive
    | succ d =>
      have w : L-2*η + 2*η = L := by omega
      have widthEq := congrArg (fun t => t*(d+1)) w
      change (L-2*η + 2*η)*(d+1) = L*(d+1) at widthEq
      rw [Nat.add_mul,Nat.mul_succ L] at widthEq
      have hi : 2*(L-2*η)*(d+1) ≤ 2*L*(d+1) := by
        rw [Nat.mul_assoc,Nat.mul_assoc 2 L,Nat.mul_succ L]
        omega
      have impossible : ¬ 2*(L-2*η)*(d+1) ≤ 2*L*d :=
        fun le => (Nat.not_succ_le_self d) ((recover _ (Nat.le_refl _) hi d).mp le)
      rw [Nat.mul_assoc,Nat.mul_assoc 2 L] at impossible
      omega
  exact fun margin _ lo hi m => threshold margin lo hi m

/-- The lower interval endpoint follows from a charge per complete
    stroke. Partial strokes need no additional discrete assumptions. -/
theorem charge_lower (h : Backward R) {u : List (Move A)}
    (best : Shortest (Walk R) x y u) {w : List (Stroke A)} (route : Path R w x y)
    {C V : Nat} (charge : C*w.length ≤ V) : 2*C*u.length ≤ V := by
  have le := (encode_shortest h _ _ _ |>.mpr best).2 w route
  rw [encode_length] at le
  rw [Nat.mul_comm 2 C, Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left C le) charge

end LaneDecoder
