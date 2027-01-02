prelude
import Init

/-!
Exceptional edge relations in research/spaces/third_row.md.

The values may be in any abelian group, including the quotient after
degree-two identifications. Sum the oriented boundaries of triangles
with these values. Boundary squared is zero at each vertex. If ordinary
edges have value zero, this identity alone eliminates a forest and
identifies all edge values up to sign on a single circuit.

A forest is specified by the leaf property for every nonempty subset
of its edges. Circuit propagation uses paths through vertices incident
to just the two indicated exceptional edges. No quotient computation
or recognition of a simplicial complex is performed here.
-/

namespace TorsionVertex

class Abelian (G : Type) [Add G] [Neg G] [OfNat G 0] : Prop where
  assoc : ∀ a b c : G, a+b+c = a+(b+c)
  comm : ∀ a b : G, a+b=b+a
  zero : ∀ a : G, a+0=a
  inverse : ∀ a : G, a + -a = 0
  twice : ∀ a : G, -(-a) = a
  distribute : ∀ a b : G, -(a+b) = -a + -b

variable {V E G : Type} [Add G] [Neg G] [OfNat G 0] [Abelian G]
open Abelian

local instance : Std.Associative (α := G) (· + ·) := ⟨assoc⟩
local instance : Std.Commutative (α := G) (· + ·) := ⟨comm⟩

theorem zero_left (x : G) : 0+x=x := by rw [comm,zero]
theorem neg_zero : -(0 : G) = 0 := by
  have h := inverse (0 : G)
  rw [zero_left] at h
  exact h

theorem opposite {x y : G} (h : x+y=0) : x = -y := by
  have eq : x + (y + -y) = 0 + -y := by rw [← assoc,h]
  rw [inverse,zero,zero_left] at eq
  exact eq

def Same (x y : G) := x = y ∨ x = -y

theorem follow {x y z : G} (xy : Same x y) (yz : Same y z) : Same x z := by
  rcases xy with rfl | rfl
  · exact yz
  rcases yz with rfl | rfl
  · exact .inr rfl
  exact .inl (twice _)

def sum (f : E → G) : List E → G
  | [] => 0
  | e :: es => f e + sum f es

theorem sum_empty (es : List E) : sum (fun _ => (0 : G)) es = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [sum,ih,zero]

theorem sum_add (es : List E) (f g : E → G) :
    sum (fun e => f e + g e) es = sum f es + sum g es := by
  induction es with
  | nil => exact (zero _).symm
  | cons e es ih => simp only [sum,ih]; ac_rfl

variable [DecidableEq E] [DecidableEq V]

def spike (e : E) (x : G) (j : E) : G := if j = e then x else 0

theorem sum_spike (e : E) (x : G) (es : List E) (nd : es.Nodup) :
    sum (spike e x) es = if e ∈ es then x else 0 := by
  induction es with
  | nil => simp [sum]
  | cons a es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [sum,ih tail]
    by_cases eq : a = e
    · subst a
      simp [spike,fresh,zero]
    simp [spike,eq,Ne.symm eq,zero_left]

structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  proper : ∀ e, src e ≠ dst e
  edges : List E
  nodup : edges.Nodup
  listed : ∀ e, e ∈ edges

structure Dart (E : Type) where
  edge : E
  reverse : Bool

structure Triangle (E G : Type) where
  a : Dart E
  b : Dart E
  c : Dart E
  value : G

namespace Graph
variable (K : Graph V E)

def incident (v : V) (e : E) := K.src e = v ∨ K.dst e = v

def give (v : V) (e : E) (x : G) :=
  (if K.src e = v then x else 0) + (if K.dst e = v then -x else 0)

def div (f : E → G) (v : V) := sum (fun e => K.give v e (f e)) K.edges

def Balanced (f : E → G) := ∀ v, K.div f v = 0

omit [DecidableEq E] in
theorem give_zero (v : V) (e : E) : K.give v e (0 : G) = 0 := by
  simp [give,neg_zero,zero]

omit [DecidableEq E] in
theorem give_add (v : V) (e : E) (x y : G) :
    K.give v e (x+y) = K.give v e x + K.give v e y := by
  unfold give
  by_cases s : K.src e = v <;> by_cases d : K.dst e = v <;>
    simp [s,d,distribute,zero,zero_left] <;> ac_rfl

omit [DecidableEq E] in
theorem div_add (f g : E → G) (v : V) :
    K.div (fun e => f e + g e) v = K.div f v + K.div g v := by
  unfold div
  simp only [give_add,sum_add]

theorem div_spike (e : E) (x : G) (v : V) :
    K.div (spike e x) v = K.give v e x := by
  have equal : (fun j => K.give v j (spike e x j)) = spike e (K.give v e x) := by
    funext j
    by_cases h : j = e
    · subst j; simp [spike]
    simp [spike,h,give_zero]
  rw [div,equal,sum_spike _ _ _ K.nodup,if_pos (K.listed _)]

def start (d : Dart E) := if d.reverse then K.dst d.edge else K.src d.edge
def finish (d : Dart E) := if d.reverse then K.src d.edge else K.dst d.edge

def closed (t : Triangle E G) :=
  K.finish t.a = K.start t.b ∧ K.finish t.b = K.start t.c ∧ K.finish t.c = K.start t.a

def along (d : Dart E) (x : G) := spike d.edge (if d.reverse then -x else x)

def row (t : Triangle E G) (e : E) :=
  along t.a t.value e + along t.b t.value e + along t.c t.value e

def rows : List (Triangle E G) → E → G
  | [], _ => 0
  | t::ts, e => row t e + rows ts e

theorem div_along (v : V) (d : Dart E) (x : G) :
    K.div (along d x) v = (if K.start d = v then x else 0) +
      (if K.finish d = v then -x else 0) := by
  unfold along
  rw [div_spike]
  cases h : d.reverse <;> simp [give,start,finish,h,twice,comm]

theorem opposite_at (x : G) (s v : V) :
    (if s = v then x else 0) + (if s = v then -x else 0) = 0 := by
  by_cases eq : s = v <;> simp [eq,inverse,zero]

theorem triangle_zero {t : Triangle E G} (h : K.closed t) : K.Balanced (row t) := by
  intro v
  unfold row
  rw [div_add,div_add,div_along,div_along,div_along,h.1,h.2.1,h.2.2]
  have cancel (a b c : V) :
      ((if a = v then t.value else 0) + (if a = v then -t.value else 0)) +
      ((if b = v then t.value else 0) + (if b = v then -t.value else 0)) +
      ((if c = v then t.value else 0) + (if c = v then -t.value else 0)) = 0 := by
    rw [opposite_at,opposite_at,opposite_at,zero,zero]
  exact Eq.trans (by ac_rfl) (cancel (K.start t.a) (K.start t.b) (K.start t.c))

theorem boundary_squared {ts : List (Triangle E G)} (h : ∀ t ∈ ts, K.closed t) :
    K.Balanced (rows ts) := by
  induction ts with
  | nil =>
    intro v
    simp only [div,rows,give_zero,sum_empty]
  | cons t ts ih =>
    have first := K.triangle_zero (h t (List.Mem.head _))
    have rest := ih (fun y mem => h y (List.Mem.tail _ mem))
    intro v
    change K.div (fun e => row t e + rows ts e) v = 0
    rw [div_add,first v,rest v,zero]

omit [DecidableEq E] in
theorem unit_incidence {v : V} {e : E} (h : K.incident v e) (x : G) :
    Same (K.give v e x) x := by
  rcases h with rfl | rfl
  · left; simp [give,Ne.symm (K.proper e),zero]
  right; simp [give,K.proper e,zero_left]

omit [DecidableEq E] in
theorem absent {v : V} {e : E} (h : ¬ K.incident v e) (x : G) :
    K.give v e x = 0 := by
  have a : K.src e ≠ v := fun eq => h (.inl eq)
  have b : K.dst e ≠ v := fun eq => h (.inr eq)
  simp [give,a,b,zero]

variable {K} {f : E → G} {x y : E} {v : V}

theorem leaf (balance : K.Balanced f) (onX : K.incident v x)
    (only : ∀ e, K.incident v e → f e ≠ 0 → e = x) : f x = 0 := by
  have eq : (fun e => K.give v e (f e)) = spike x (K.give v x (f x)) := by
    funext e
    by_cases same : e = x
    · subst e; simp [spike]
    rw [spike,if_neg same]
    by_cases edge : K.incident v e
    · have vanish : f e = 0 := Classical.byContradiction (fun h => same (only e edge h))
      rw [vanish,give_zero]
    exact K.absent edge _
  have h := balance v
  rw [div,eq,sum_spike _ _ _ K.nodup,if_pos (K.listed _)] at h
  rcases K.unit_incidence onX (f x) with a | a
  · exact a.symm.trans h
  have e := a.symm.trans h
  exact (twice _).symm.trans ((congrArg Neg.neg e).trans neg_zero)

theorem through (balance : K.Balanced f) (onX : K.incident v x) (onY : K.incident v y)
    (ne : x ≠ y) (only : ∀ e, K.incident v e → f e ≠ 0 → e = x ∨ e = y) :
    Same (f x) (f y) := by
  have eq : (fun e => K.give v e (f e)) =
      fun e => spike x (K.give v x (f x)) e + spike y (K.give v y (f y)) e := by
    funext e
    by_cases a : e = x
    · subst e; simp [spike,ne,zero]
    by_cases b : e = y
    · subst e; simp [spike,Ne.symm ne,zero_left]
    simp only [spike,if_neg a,if_neg b,zero]
    by_cases edge : K.incident v e
    · have gone : f e = 0 := Classical.byContradiction
        (fun h => (only e edge h).elim a b)
      rw [gone,give_zero]
    exact K.absent edge _
  have h := balance v
  rw [div,eq,sum_add,sum_spike _ _ _ K.nodup,sum_spike _ _ _ K.nodup,
      if_pos (K.listed x),if_pos (K.listed y)] at h
  have rev : Same (f x) (K.give v x (f x)) := by
    rcases K.unit_incidence onX (f x) with he | he
    · exact .inl he.symm
    exact .inr (by rw [he,twice])
  exact follow rev (follow (.inr (opposite h)) (K.unit_incidence onY _))

def Supported (s : E → Prop) (f : E → G) := ∀ e, f e ≠ 0 → s e

/-- Leaf characterization of a finite forest. -/
def Forest (K : Graph V E) (s : E → Prop) :=
  ∀ u : E → Prop, (∀ e, u e → s e) → (∃ e, u e) →
    ∃ v x, u x ∧ K.incident v x ∧ ∀ e, K.incident v e → u e → e = x

theorem forest {s : E → Prop} (balance : K.Balanced f)
    (active : Supported s f) (trees : K.Forest s) : ∀ e, f e = 0 := by
  intro e
  apply Classical.byContradiction
  intro ne
  obtain ⟨_,_,nz,h,only⟩ := trees (fun x => f x ≠ 0) active ⟨e,ne⟩
  exact nz (leaf balance h only)

/-- The same argument peels attached trees down to any prescribed core. -/
def Peels (K : Graph V E) (s core : E → Prop) :=
  ∀ u : E → Prop, (∀ e, u e → s e) → (∃ e, u e ∧ ¬ core e) →
    ∃ v x, u x ∧ K.incident v x ∧ ∀ e, K.incident v e → u e → e = x

theorem peel {s core : E → Prop} (balance : K.Balanced f) (active : Supported s f)
    (trim : K.Peels s core) : Supported core f := by
  intro e ne
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,nz,h,only⟩ := trim (fun x => f x ≠ 0) active ⟨e,ne,no⟩
  exact nz (leaf balance h only)

def Link (K : Graph V E) (s : E → Prop) (x y : E) :=
  x ≠ y ∧ ∃ v, K.incident v x ∧ K.incident v y ∧
    ∀ e, K.incident v e → s e → e = x ∨ e = y

inductive Walk (K : Graph V E) (s : E → Prop) (x : E) : E → Prop
  | start : Walk K s x x
  | step {y z} : Walk K s x y → K.Link s y z → Walk K s x z

theorem propagate {s : E → Prop} (balance : K.Balanced f) (active : Supported s f)
    (walk : K.Walk s x y) : Same (f x) (f y) := by
  induction walk with
  | start => exact .inl rfl
  | step _ link ih =>
    obtain ⟨ne,v,a,b,only⟩ := link
    exact follow ih (through balance a b ne (fun e h nz => only e h (active e nz)))

def Circuit (K : Graph V E) (s : E → Prop) :=
  ∀ x y, s x → s y → K.Walk s x y

theorem circuit {s : E → Prop} (balance : K.Balanced f) (active : Supported s f)
    (loop : K.Circuit s) (base : s x) : ∀ e, s e → Same (f x) (f e) :=
  fun e h => propagate balance active (loop x e base h)

theorem triangle_circuit {ts : List (Triangle E G)} {s : E → Prop}
    (closed : ∀ t ∈ ts, K.closed t) (active : Supported s (rows ts))
    (loop : K.Circuit s) (base : s x) : ∀ e, s e → Same (rows ts x) (rows ts e) :=
  circuit (K.boundary_squared closed) active loop base

end Graph

omit [DecidableEq E]

instance : Abelian Int where
  assoc := Int.add_assoc
  comm := Int.add_comm
  zero := Int.add_zero
  inverse := by intros; omega
  twice := Int.neg_neg
  distribute := by intros; omega

/-! The two possible amplitude patterns at a mod-five edge. -/

def Amplitude (x : Int) := x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2

abbrev Pattern (x y z : Int) :=
  (x = 1 ∧ y = 2 ∧ z = 2) ∨ (x = -1 ∧ y = -2 ∧ z = -2) ∨
  (x = -2 ∧ y = 1 ∧ z = 1) ∨ (x = 2 ∧ y = -1 ∧ z = -1)

theorem degree_two {x y : Int} (a : Amplitude x) (b : Amplitude y)
    (edge : (x+y) % 5 = 0) : x = -y := by
  unfold Amplitude at *
  omega

set_option maxHeartbeats 800000 in
theorem degree_three {x y z : Int} (a : Amplitude x) (b : Amplitude y) (c : Amplitude z) :
    (x+y+z) % 5 = 0 ↔ Pattern x y z ∨ Pattern y z x ∨ Pattern z x y := by
  unfold Amplitude at *
  rcases a with rfl | rfl | rfl | rfl <;>
    rcases b with rfl | rfl | rfl | rfl <;>
    rcases c with rfl | rfl | rfl | rfl <;> decide

def Independent (f g : E → Int) :=
  ∀ a b : Int, (∀ e, a * f e + b * g e = 0) → a = 0 ∧ b = 0

def columnSum {I : Type} (cols : I → E → Int) (indices : List I) (coef : I → Int)
    (e : E) : Int := sum (fun i => coef i * cols i e) indices

theorem split_sum {I : Type} (cols : I → E → Int) (indices : List I)
    (f g : I → Int) (a b : Int) (e : E) :
    columnSum cols indices (fun i => a*f i + b*g i) e =
    a * columnSum cols indices f e + b * columnSum cols indices g e := by
  unfold columnSum
  induction indices with
  | nil => simp [sum]
  | cons i indices ih =>
    simp only [sum, ih]
    simp only [Int.add_mul, Int.mul_assoc, Int.mul_add]
    ac_rfl

/-- Disjoint amplitude classes with one witness apiece yield independent
    integer boundary flows when the triangle columns are independent. -/
theorem classes_independent {I : Type} (cols : I → E → Int) (indices : List I)
    (rank : ∀ coef, (∀ e, columnSum cols indices coef e = 0) → ∀ i ∈ indices, coef i = 0)
    (side : I → Bool) (left : ∃ i ∈ indices, side i = false)
    (right : ∃ i ∈ indices, side i = true) :
    Independent (columnSum cols indices (fun i => if side i then 0 else 1))
      (columnSum cols indices (fun i => if side i then 1 else 0)) := by
  intro a b h
  obtain ⟨i,mi,li⟩ := left
  obtain ⟨j,mj,rj⟩ := right
  let f := fun i => if side i then (0 : Int) else 1
  let g := fun i => if side i then (1 : Int) else 0
  have zero := rank (fun i => a*f i + b*g i) (fun e => (split_sum cols indices f g a b e).trans (h e))
  exact ⟨by simpa [f,g,li] using zero i mi, by simpa [f,g,rj] using zero j mj⟩

/-- Transform the two signed amplitude totals to integer weights. The
    combined absolute cost is at most the excess over degree two. -/
theorem edge_budget {x y : Int} {d : Nat} (minimum : 2 ≤ d)
    (cap : x.natAbs + y.natAbs ≤ d) (edge : (x + 2*y) % 5 = 0) :
    (2*x-y) % 5 = 0 ∧ ((x+2*y)/5).natAbs + ((2*x-y)/5).natAbs ≤ d - 2 := by
  omega

def first (f g : E → Int) (e : E) := (f e + 2*g e)/5
def second (f g : E → Int) (e : E) := (2*f e - g e)/5

theorem recovered {f g : E → Int} (modulo : ∀ e, (f e + 2*g e) % 5 = 0) (e : E) :
    f e + 2*g e = 5*first f g e ∧ 2*f e - g e = 5*second f g e := by
  have h := modulo e
  unfold first second
  omega

theorem independent_transform {f g : E → Int} (indep : Independent f g)
    (modulo : ∀ e, (f e + 2*g e) % 5 = 0) :
    Independent (first f g) (second f g) := by
  intro a b both
  have zero := indep (a+b*2) (a*2-b) (by
    intro e
    obtain ⟨one,two⟩ := recovered modulo e
    have h : a * (f e + 2*g e) + b * (2*f e - g e) = 0 := by
      rw [one,two,Int.mul_left_comm a 5,Int.mul_left_comm b 5,← Int.mul_add,both,Int.mul_zero]
    rw [Int.mul_add,Int.mul_sub,← Int.mul_assoc a 2,← Int.mul_assoc b 2] at h
    rw [Int.add_mul,Int.sub_mul]
    omega)
  omega

theorem balanced_transform {K : Graph V E} {f g : E → Int}
    (left : K.Balanced f) (right : K.Balanced g) (modulo : ∀ e, (f e + 2*g e) % 5 = 0) :
    K.Balanced (first f g) ∧ K.Balanced (second f g) := by
  have step (v : V) (es : List E) :
      let atV := fun (h : E → Int) => sum (fun e => K.give v e (h e)) es
      atV f + 2*atV g = 5*atV (first f g) ∧ 2*atV f - atV g = 5*atV (second f g) := by
    induction es with
    | nil => simp [sum]
    | cons e es ih =>
      have h := recovered modulo e
      dsimp [sum,Graph.give] at ih ⊢
      by_cases a : K.src e = v <;> by_cases b : K.dst e = v <;>
        simp only [a,b,if_true,if_false] <;> omega
  constructor <;> intro v <;> have h := step v K.edges <;>
    change K.div f v + 2*K.div g v = 5*K.div (first f g) v ∧
      2*K.div f v - K.div g v = 5*K.div (second f g) v at h <;>
    rw [left v,right v] at h <;> omega

def mass (f : E → Int) (es : List E) : Nat := sum (fun e => (f e).natAbs) es

theorem total_budget (f g : E → Int) (d : E → Nat) (es : List E)
    (minimum : ∀ e, 2 ≤ d e) (cap : ∀ e, (f e).natAbs + (g e).natAbs ≤ d e)
    (modulo : ∀ e, (f e + 2*g e) % 5 = 0) :
    mass (first f g) es + mass (second f g) es ≤ sum (fun e => d e - 2) es := by
  unfold mass first second
  induction es with
  | nil => simp [sum]
  | cons e es ih =>
    have bound := (edge_budget (minimum e) (cap e) (modulo e)).2
    simp only [sum]
    omega

end TorsionVertex
