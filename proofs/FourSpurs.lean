import Init

/-!
Algebraic and combinatorial part of four_bodies.md. Faces are sets of
vertices, so two copies of the same unordered face cannot receive different
labels. The interval and uniqueness results concern fixed direction data.
Geometric realization, compactness and topological isolation are external.
-/
namespace FourSpurs

variable {A : Type}

def Edge (e : A → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ x, e x ↔ x = a ∨ x = b

def Triangle (f : A → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, f x ↔ x = a ∨ x = b ∨ x = c

def Subface (e f : A → Prop) : Prop := ∀ x, e x → f x

theorem triangle_full {f : A → Prop} (tri : Triangle f) {x y z : A}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (fx : f x) (fy : f y) (fz : f z) {w : A} (fw : f w) :
    w = x ∨ w = y ∨ w = z := by
  obtain ⟨a,b,c,_,_,_,h⟩ := tri
  rcases (h x).mp fx with rfl|rfl|rfl <;>
    rcases (h y).mp fy with rfl|rfl|rfl <;>
    rcases (h z).mp fz with rfl|rfl|rfl <;>
    first | contradiction | (rcases (h w).mp fw with rfl|rfl|rfl <;> simp)

theorem forced_triangle {v : A} {e f : A → Prop} (edge : Edge e) (tri : Triangle f)
    (bad : ¬ e v) (inside : f v) (inc : Subface e f) :
    f = fun x => x = v ∨ e x := by
  obtain ⟨a,b,ab,h⟩ := edge
  have ea := (h a).mpr (Or.inl rfl)
  have eb := (h b).mpr (Or.inr rfl)
  have va : v ≠ a := fun eq => bad (eq.symm ▸ ea)
  have vb : v ≠ b := fun eq => bad (eq.symm ▸ eb)
  funext x
  apply propext
  constructor
  · intro fx
    exact (triangle_full tri va vb ab inside (inc a ea) (inc b eb) fx).imp
      id (h x).mpr
  · rintro (rfl|ex)
    · exact inside
    · exact inc x ex

theorem no_edge {v : A} {e f : A → Prop} (bad : ¬ f v) (ve : e v)
    (ef : Subface e f) : False := bad (ef v ve)

theorem forced_vertex {v w : A} {e f : A → Prop} (edge : Edge e)
    (bad : ¬ Subface e f) (ev : e v) (fv : f v) (ew : e w) (fw : f w) : v = w := by
  obtain ⟨a,b,_,h⟩ := edge
  rcases (h v).mp ev with rfl|rfl <;> rcases (h w).mp ew with rfl|rfl
  · rfl
  · exact False.elim (bad (fun x hx => ((h x).mp hx).elim
      (fun eq => eq.symm ▸ fv) (fun eq => eq.symm ▸ fw)))
  · exact False.elim (bad (fun x hx => ((h x).mp hx).elim
      (fun eq => eq.symm ▸ fw) (fun eq => eq.symm ▸ fv)))
  · rfl

inductive Pair | ve | vf | ef deriving DecidableEq

structure Faces (A : Type) where
  v : A
  e : A → Prop
  f : A → Prop
  edge : Edge e
  tri : Triangle f

def Bad (t : Faces A) : Pair → Prop
  | .ve => ¬ t.e t.v
  | .vf => ¬ t.f t.v
  | .ef => ¬ Subface t.e t.f

def Agree (t u : Faces A) : Pair → Prop
  | .ve => t.v = u.v ∧ t.e = u.e
  | .vf => t.v = u.v ∧ t.f = u.f
  | .ef => t.e = u.e ∧ t.f = u.f

def Sole (t : Faces A) (p : Pair) : Prop :=
  Bad t p ∧ ∀ q, Bad t q → p = q

theorem sole_neighbor {t u : Faces A} {p : Pair} (s : Sole t p) (r : Sole u p)
    (same : Agree t u p) : t = u := by
  cases t with
  | mk v e f edge tri =>
    cases u with
    | mk w d g edge' tri' =>
      cases p <;> simp only [Sole,Bad,Agree] at s r same
      · rcases same with ⟨rfl,rfl⟩
        have a := forced_triangle edge tri s.1
          (Classical.byContradiction (fun h => absurd (s.2 .vf h) (by decide)))
          (Classical.byContradiction (fun h => absurd (s.2 .ef h) (by decide)))
        have b := forced_triangle edge tri' r.1
          (Classical.byContradiction (fun h => absurd (r.2 .vf h) (by decide)))
          (Classical.byContradiction (fun h => absurd (r.2 .ef h) (by decide)))
        cases a.trans b.symm
        rfl
      · exact False.elim (no_edge (e := e) s.1
          (Classical.byContradiction (fun h => absurd (s.2 .ve h) (by decide)))
          (Classical.byContradiction (fun h => absurd (s.2 .ef h) (by decide))))
      · rcases same with ⟨rfl,rfl⟩
        have eq : v = w := forced_vertex edge s.1
          (Classical.byContradiction (fun h => absurd (s.2 .ve h) (by decide)))
          (Classical.byContradiction (fun h => absurd (s.2 .vf h) (by decide)))
          (Classical.byContradiction (fun h => absurd (r.2 .ve h) (by decide)))
          (Classical.byContradiction (fun h => absurd (r.2 .vf h) (by decide)))
        cases eq
        rfl

/-! Products of nonnegative masses. Ratios use cross multiplication.
    A common nonzero total allows integral as well as unit normalization. -/

class Scalar (R : Type) extends Add R, Mul R, OfNat R 0 where
  assoc : ∀ x y z : R, x*y*z = x*(y*z)
  comm : ∀ x y : R, x*y = y*x
  dist : ∀ x y z : R, x*(y+z) = x*y+x*z
  mul_zero : ∀ a : R, a*0 = 0
  cancel : ∀ {x y z : R}, x ≠ 0 → x*y = x*z → y = z
  group : ∀ x y z : R, x+y+z = x+(y+z)
  swap : ∀ x y : R, x+y = y+x
  plusCancel : ∀ {x y z : R}, x+y = x+z → y = z
  right : ∀ x : R, x+0 = x
  nonzero : ∀ {x y : R}, x ≠ 0 → x+y ≠ 0

instance : Scalar Nat where
  assoc := Nat.mul_assoc
  comm := Nat.mul_comm
  dist := Nat.mul_add
  mul_zero := Nat.mul_zero
  cancel := by intro x y z h e; exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < x) e
  group := Nat.add_assoc
  swap := Nat.add_comm
  plusCancel := Nat.add_left_cancel
  right := Nat.add_zero
  nonzero := by intros; omega

open Scalar
variable {R : Type} [Scalar R]

structure Mass (R : Type) where
  v : R
  e : R
  f : R

def total (x : Mass R) := x.v+x.e+x.f

def left (x : Mass R) : Pair → R
  | .ve | .vf => x.v
  | .ef => x.e

def rightMass (x : Mass R) : Pair → R
  | .ve => x.e
  | .vf | .ef => x.f

def third (x : Mass R) : Pair → R
  | .ve => x.f
  | .vf => x.e
  | .ef => x.v

def size (x : Mass R) (p : Pair) := left x p + rightMass x p

def Active (x : Mass R) (p : Pair) := left x p ≠ 0 ∧ rightMass x p ≠ 0

def Full (x : Mass R) := x.v ≠ 0 ∧ x.e ≠ 0 ∧ x.f ≠ 0

def Proportional (x y : Mass R) (p : Pair) :=
  left x p * rightMass y p = left y p * rightMass x p

theorem split_mass (x : Mass R) (p : Pair) : size x p + third x p = total x := by
  cases p <;> simp only [size,left,rightMass,third,total]
  · rw [group,swap x.f,← group]
  · rw [swap,group]

theorem full_iff (x : Mass R) (p : Pair) :
    Full x ↔ Active x p ∧ third x p ≠ 0 := by
  cases p <;> simp only [Full,Active,left,rightMass,third] <;>
    simp only [and_assoc,and_comm,and_left_comm]

theorem two_active {x : Mass R} {p q : Pair} (diff : p ≠ q)
    (hp : Active x p) (hq : Active x q) : Full x := by
  cases p <;> cases q <;> first
    | exact False.elim (diff rfl)
    | (simp only [Active,left,rightMass] at hp hq
       refine ⟨?_,?_,?_⟩ <;> first | exact hp.1 | exact hp.2 | exact hq.1 | exact hq.2)

/-- A triangle-plane constraint reads d*x_i = e*x_j. Once the
    directions and witness are fixed, its ratio is unique. -/
def Plane (x : Mass R) (p : Pair) (d e : R) :=
  d * left x p = e * rightMass x p

theorem fixed_ratio {x y : Mass R} {p : Pair} {d e : R} (nz : d ≠ 0)
    (h : Plane x p d e) (g : Plane y p d e) : Proportional x y p := by
  unfold Plane at h g
  unfold Proportional
  apply cancel nz
  rw [← assoc,h,assoc,comm (rightMass x p),← assoc,← g,assoc]

theorem split_unique {a b c d : R} (a0 : a ≠ 0)
    (sum : a+b = c+d) (eq : a*d = c*b) : a = c ∧ b = d := by
  have e : a*(a+b) = c*(a+b) := by
    calc
      a*(a+b) = a*(c+d) := congrArg (fun t => a*t) sum
      _ = c*(a+b) := by rw [dist,eq,comm a c,dist]
  rw [comm a,comm c] at e
  have ac := cancel (nonzero (y := b) a0) e
  rw [ac] at sum
  exact ⟨ac,plusCancel sum⟩

theorem same_size {x y : Mass R} {p : Pair} (hp : Active x p)
    (eq : Proportional x y p) (s : size x p = size y p)
    (sum : total x = total y) : x = y := by
  obtain ⟨l,r⟩ := split_unique hp.1 s eq
  rw [← split_mass x p,← split_mass y p,s] at sum
  have t := plusCancel sum
  cases x
  cases y
  cases p <;> simp only [left,rightMass,third] at l r t <;>
    cases l <;> cases r <;> cases t <;> rfl

theorem reverse_ratio {x x' y y' : R} (h : x*y' = x'*y) :
    y*x' = y'*x := by rw [comm y,comm y',h]

theorem extend_ratio {a b c d e f : R} (nz : b ≠ 0)
    (ab : a*e = d*b) (bc : b*f = e*c) : a*f = d*c := by
  apply cancel nz
  rw [← assoc,comm b a,assoc,bc,← assoc,ab,comm d b,assoc]

theorem complete_ratios {x y : Mass R} {p q : Pair}
    (full : Full x) (different : p ≠ q)
    (h : Proportional x y p) (g : Proportional x y q) :
    Proportional x y .ve ∧ Proportional x y .vf := by
  cases p <;> cases q
  · exact False.elim (different rfl)
  · exact ⟨h,g⟩
  · exact ⟨h,extend_ratio full.2.1 h g⟩
  · exact ⟨g,h⟩
  · exact False.elim (different rfl)
  · exact ⟨extend_ratio full.2.2 h (reverse_ratio g),h⟩
  · exact ⟨g,extend_ratio full.2.1 g h⟩
  · exact ⟨extend_ratio full.2.2 g (reverse_ratio h),g⟩
  · exact False.elim (different rfl)

/-- Two active pairs and fixed ratios determine all three masses.
    Only one of the two candidate triples needs positivity hypotheses. -/
theorem two_ratios {x y : Mass R} {p q : Pair}
    (hp : Active x p) (hq : Active x q) (different : p ≠ q)
    (h : Proportional x y p) (g : Proportional x y q)
    (norm : total x = total y) : x = y := by
  have full := two_active different hp hq
  obtain ⟨r,s⟩ := complete_ratios full different h g
  simp only [Proportional,left,rightMass] at r s
  rw [total,total,group,group] at norm
  have cross : x.v*(y.e+y.f) = y.v*(x.e+x.f) := by rw [dist,dist,r,s]
  have same := (split_unique full.1 norm cross).1
  rw [← same] at r s
  have e := cancel full.1 r
  have f := cancel full.1 s
  cases x
  cases y
  cases same
  cases e
  cases f
  rfl

theorem two_planes {x y : Mass R} {p q : Pair} {a b c d : R}
    (hp : Active x p) (hq : Active x q) (different : p ≠ q)
    (ha : a ≠ 0) (hc : c ≠ 0)
    (xp : Plane x p a b) (yp : Plane y p a b)
    (xq : Plane x q c d) (yq : Plane y q c d)
    (norm : total x = total y) : x = y :=
  two_ratios hp hq different (fixed_ratio ha xp yp) (fixed_ratio hc xq yq) norm

/-! Classifying extra poses. K filters triples of genuine labels.
    The ambient vertex type may include dummy labels so that missing
    colors still have an arbitrary representative at zero mass. -/

def Extra (t : Faces A) (x : Mass R) (p : Pair) := Bad t p ∧ Active x p

def Single (t : Faces A) (x : Mass R) (p : Pair) : Prop :=
  Extra t x p ∧ ∀ q, Extra t x q → p = q

def Multiple (t : Faces A) (x : Mass R) : Prop :=
  ∃ p q, p ≠ q ∧ Extra t x p ∧ Extra t x q

/-- Used only for extra poses with at least two active colors.
    The labels on inactive colors have no effect on their pose. -/
def Visible (t u : Faces A) (x : Mass R) :=
  ∀ p, Active x p → Agree t u p

def Anchor (K : Faces A → Prop) (t : Faces A) (p : Pair) (u : Faces A) : Prop :=
  K u ∧ Sole u p ∧ Agree t u p

variable {K : Faces A → Prop} {t u v : Faces A} {x y : Mass R} {p q : Pair}

theorem agree_symm (h : Agree t u p) : Agree u t p := by
  cases p <;> exact ⟨h.1.symm,h.2.symm⟩

theorem agree_trans (a : Agree t u p) (b : Agree u v p) : Agree t v p := by
  cases p <;> exact ⟨a.1.trans b.1,a.2.trans b.2⟩

theorem agree_bad (h : Agree t u p) (bad : Bad t p) : Bad u p := by
  cases p <;> simp only [Agree,Bad] at * <;> rw [← h.1,← h.2] <;> exact bad

theorem visible_extra (h : Visible t u x) (e : Extra t x p) : Extra u x p :=
  ⟨agree_bad (h p e.2) e.1,e.2⟩

theorem visible_single (h : Visible t u x) (e : Single t x p) : Single u x p :=
  ⟨visible_extra h e.1,fun _ k => e.2 _ (visible_extra
    (fun i hi => agree_symm (h i hi)) k)⟩

theorem single_full (s : Single t x p) (full : Full x) : Sole t p :=
  ⟨s.1.1,fun i hi => s.2 i ⟨hi,((full_iff x i).mp full).1⟩⟩

theorem anchor_unique (a : Anchor K t p u) (b : Anchor K t p v) : u = v :=
  sole_neighbor a.2.1 b.2.1 (agree_trans (agree_symm a.2.2) b.2.2)

theorem anchor_visible (s : Single t x p) (a : Anchor K t p u) : Visible t u x := by
  intro q hq
  by_cases e : p = q
  · exact e ▸ a.2.2
  · have t_eq := sole_neighbor (single_full s (two_active e s.1.2 hq)) a.2.1 a.2.2
    rw [t_eq]
    cases q <;> exact ⟨rfl,rfl⟩

theorem missing_full_size (kt : Full x → K t) (s : Single t x p)
    (no : ¬ ∃ u, Anchor K t p u) : size x p = total x := by
  have z : third x p = 0 := by
    apply Classical.byContradiction
    intro nz
    have all := (full_iff _ _).mpr ⟨s.1.2,nz⟩
    exact no ⟨t,kt all,single_full s all,by cases p <;> exact ⟨rfl,rfl⟩⟩
  rw [← split_mass x p,z,right]

/-- Away from the attached end, two putative spur labels representing
    the same pose agree, even when the third mass vanishes. -/
theorem spur_disjoint (hp : Sole t p) (hq : Sole u q)
    (ap : Active x p) (aq : Active x q) (vis : Visible t u x) : p = q ∧ t = u := by
  have e := (hq.2 p (agree_bad (vis p ap) hp.1)).symm
  cases e
  exact ⟨rfl,sole_neighbor hp hq (vis p aq)⟩

theorem multiple_disjoint (many : Multiple t x) (vis : Visible t u x) (one : Sole u p) :
    False := by
  obtain ⟨a,b,diff,ha,hb⟩ := many
  exact diff ((one.2 a (visible_extra vis ha).1).symm.trans
    (one.2 b (visible_extra vis hb).1))

theorem missing_disjoint (single : Single t x p) (no : ¬ ∃ u, Anchor K t p u)
    (ku : K u) (vis : Visible t u x) (one : Sole u q) : False := by
  have a := vis p single.1.2
  have qp := one.2 p (agree_bad a single.1.1)
  cases qp
  exact no ⟨u,ku,one,a⟩

theorem classify (kt : Full x → K t) :
    (∀ i, ¬ Extra t x i) ∨
    (∃ i u, Single t x i ∧ Anchor K t i u ∧ Visible t u x) ∨
    (∃ i, Single t x i ∧ (¬ ∃ u, Anchor K t i u) ∧ size x i = total x) ∨
    (Multiple t x ∧ Full x) := by
  by_cases any : ∃ i, Extra t x i
  · obtain ⟨i,hi⟩ := any
    by_cases more : ∃ j, i ≠ j ∧ Extra t x j
    · obtain ⟨j,diff,hj⟩ := more
      exact Or.inr (Or.inr (Or.inr ⟨⟨i,j,diff,hi,hj⟩,two_active diff hi.2 hj.2⟩))
    have one : Single t x i :=
      ⟨hi,fun j h => Classical.byContradiction (fun e => more ⟨j,e,h⟩)⟩
    by_cases base : ∃ u, Anchor K t i u
    · obtain ⟨u,a⟩ := base
      exact Or.inr (Or.inl ⟨i,u,one,a,anchor_visible one a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i,one,base,missing_full_size kt one base⟩))
  · exact Or.inl (fun i h => any ⟨i,h⟩)

/-! A finite list of positive-ratio hits for each pair. Each entry is
    obtained after testing an allowed triangle at unit combined mass.
    For one ratio, all the accepted sizes form one initial interval. -/

class SizeOrder (R : Type) [Scalar R] extends LE R where
  refl : ∀ a : R, a ≤ a
  trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  compare : ∀ a b : R, a ≤ b ∨ b ≤ a
  bottom : ∀ a : R, 0 ≤ a

instance : SizeOrder Nat where
  refl := Nat.le_refl
  trans := Nat.le_trans
  antisymm := Nat.le_antisymm
  compare := Nat.le_total
  bottom := Nat.zero_le

structure Entry (R : Type) [Scalar R] where
  d : R
  e : R
  cap : R
  nz : d ≠ 0

variable {a b : Entry R}

def Along (x : Mass R) (p : Pair) (a : Entry R) := Plane x p a.d a.e
def Aligned (a b : Entry R) := a.d*b.e = b.d*a.e

theorem same_line (hx : Active x p) (h : Along x p a) :
    Along x p b ↔ Aligned a b := by
  unfold Along Plane at *
  unfold Aligned
  constructor
  · intro g
    apply cancel hx.2
    rw [comm _ (a.d*b.e),assoc,← g,
      comm (rightMass x p) (b.d*a.e),assoc,← h]
    rw [← assoc,comm a.d b.d,assoc]
  · intro g
    apply cancel a.nz
    rw [← assoc,comm a.d b.d,assoc,h,← assoc,← g,assoc]

variable [SizeOrder R]

def Hit (xs : List (Entry R)) (x : Mass R) (p : Pair) : Prop :=
  ∃ b ∈ xs, Along x p b ∧ size x p ≤ b.cap

def Accepts (xs : Pair → List (Entry R)) (t : Faces A) (x : Mass R) : Prop :=
  ∀ i, Extra t x i → Hit (xs i) x i

open Classical in
noncomputable def cap (a : Entry R) : List (Entry R) → R
  | [] => 0
  | b::bs =>
    if Aligned a b ∧ cap a bs ≤ b.cap then b.cap else cap a bs

theorem cap_iff (a : Entry R) (xs : List (Entry R)) {s : R} (nz : s ≠ 0) :
    s ≤ cap a xs ↔ ∃ b ∈ xs, Aligned a b ∧ s ≤ b.cap := by
  induction xs with
  | nil =>
    simp only [cap,List.not_mem_nil,false_and,exists_false,iff_false]
    exact fun h => nz (SizeOrder.antisymm h (SizeOrder.bottom _))
  | cons b bs ih =>
    rw [cap]
    split
    · rename_i h
      constructor
      · exact fun le => ⟨b,List.mem_cons_self _ _,h.1,le⟩
      · rintro ⟨c,hc,hca,le⟩
        rcases List.mem_cons.mp hc with rfl|mem
        · exact le
        · exact SizeOrder.trans (ih.mpr ⟨_,mem,hca,le⟩) h.2
    · rename_i h
      constructor
      · intro le
        obtain ⟨c,hc,hca,le'⟩ := ih.mp le
        exact ⟨c,List.mem_cons_of_mem _ hc,hca,le'⟩
      · rintro ⟨c,hc,hca,le⟩
        rcases List.mem_cons.mp hc with rfl|mem
        · have lt := (SizeOrder.compare (cap a bs) c.cap).resolve_left
            (fun e => h ⟨hca,e⟩)
          exact SizeOrder.trans le lt
        · exact ih.mpr ⟨_,mem,hca,le⟩

theorem hit_cap (xs : List (Entry R)) (hx : Active x p) (h : Along x p a) :
    Hit xs x p ↔ size x p ≤ cap a xs := by
  rw [cap_iff _ _ (s := size x p) (nonzero hx.1)]
  simp only [Hit,same_line hx h]

theorem single_cap (xs : Pair → List (Entry R)) (one : Single t x p) (h : Along x p a) :
    Accepts xs t x ↔ size x p ≤ cap a (xs p) := by
  rw [← hit_cap _ one.1.2 h]
  constructor
  · exact fun accept => accept p one.1
  · intro hit i bad
    cases one.2 i bad
    exact hit

theorem no_neighbor_cap (xs : Pair → List (Entry R))
    (kt : Full x → K t) (one : Single t x p) (no : ¬ ∃ u, Anchor K t p u)
    (h : Along x p a) (upper : ∀ b ∈ xs p, b.cap ≤ total x) :
    Accepts xs t x ↔ cap a (xs p) = total x := by
  have full := missing_full_size kt one no
  rw [single_cap xs one h,full]
  constructor
  · intro lower
    apply SizeOrder.antisymm _ lower
    by_cases z : cap a (xs p) = 0
    · rw [z]
      exact SizeOrder.bottom _
    obtain ⟨c,hc,_,hc'⟩ := (cap_iff a (xs p) z).mp (SizeOrder.refl _)
    exact SizeOrder.trans hc' (upper c hc)
  · intro eq
    rw [eq]
    exact SizeOrder.refl _

/-! Parametrizing a spur, assuming a unit-normalized positive ratio.
    At scale s, the third mass z supplies the remainder of the budget. -/

def place (p : Pair) (u v w : R) : Mass R :=
  match p with
  | .ve => ⟨u,v,w⟩
  | .vf => ⟨u,w,v⟩
  | .ef => ⟨w,u,v⟩

def point (p : Pair) (m : Mass R) (s z : R) :=
  place p (s * left m p) (s * rightMass m p) z

omit [SizeOrder R] in
theorem point_eq (p : Pair) (m : Mass R) (s z : R) :
    left (point p m s z) p = s * left m p ∧
    rightMass (point p m s z) p = s * rightMass m p ∧
    third (point p m s z) p = z := by
  cases p <;> exact ⟨rfl,rfl,rfl⟩

omit [SizeOrder R] in
theorem positive_product {s t : R} (hs : s ≠ 0) (ht : t ≠ 0) : s*t ≠ 0 :=
  fun h => ht (cancel hs (h.trans (mul_zero s).symm))

omit [SizeOrder R] in
theorem point_active {m : Mass R} {s : R} (z : R)
    (hm : Active m p) (hs : s ≠ 0) : Active (point p m s z) p := by
  unfold Active
  rw [(point_eq _ _ _ _).1,(point_eq _ _ _ _).2.1]
  exact ⟨positive_product hs hm.1,positive_product hs hm.2⟩

omit [SizeOrder R] in
theorem point_along {m : Mass R} (s z : R) (hm : Along m p a) :
    Along (point p m s z) p a := by
  unfold Along Plane at *
  rw [(point_eq _ _ _ _).1,(point_eq _ _ _ _).2.1,← assoc,← assoc,
    comm a.d s,comm a.e s,assoc,assoc,hm]

omit [SizeOrder R] in
theorem point_size {m : Mass R} (s z : R) (unit : ∀ r, r * size m p = r) :
    size (point p m s z) p = s := by
  unfold size
  rw [(point_eq _ _ _ _).1,(point_eq _ _ _ _).2.1,← dist]
  exact unit _

omit [SizeOrder R] in
theorem point_total {m : Mass R} (s z : R) (unit : ∀ r, r * size m p = r) :
    total (point p m s z) = s+z := by
  rw [← split_mass _ p,point_size s z unit,(point_eq _ _ _ _).2.2]

omit [SizeOrder R] in
theorem root_registered (m : Mass R) (p : Pair) (z : R) (t : Faces A) (i : Pair) :
    ¬ Extra t (point p m 0 z) i := by
  have zero (y : R) : 0*y = 0 := by rw [comm,mul_zero]
  cases p <;> cases i <;> simp [point,place,Extra,Active,left,rightMass,zero]

omit [SizeOrder R] in
theorem on_line {m : Mass R} (unit : ∀ r, r * size m p = r)
    (l : Along m p a) (ax : Active x p) (lx : Along x p a) :
    x = point p m (size x p) (third x p) := by
  apply same_size ax (fixed_ratio a.nz lx (point_along _ _ l))
  · exact (point_size _ _ unit).symm
  · rw [point_total _ _ unit,split_mass]

theorem spur_interval {m : Mass R} {s : R} (z : R) (xs : Pair → List (Entry R))
    (sole : Sole t p) (unit : ∀ r, r * size m p = r)
    (am : Active m p) (l : Along m p a) (nz : s ≠ 0) :
    Accepts xs t (point p m s z) ↔ s ≤ cap a (xs p) := by
  have one : Single t (point p m s z) p :=
    ⟨⟨sole.1,point_active _ am nz⟩,fun i hi => sole.2 i hi.1⟩
  rw [single_cap xs one (point_along _ _ l),point_size _ _ unit]

/-- This is an equivalence for the entire positive part at fixed ratio.
    It covers a vanishing third mass as well as the interior. -/
theorem spur_locus {m : Mass R} (xs : Pair → List (Entry R))
    (sole : Sole t p) (unit : ∀ r, r * size m p = r)
    (am : Active m p) (l : Along m p a) (ax : Active x p) (lx : Along x p a) :
    Accepts xs t x ↔
      ∃ s z, s ≠ 0 ∧ s ≤ cap a (xs p) ∧ s+z = total x ∧ x = point p m s z := by
  constructor
  · intro accepted
    have h := on_line unit l ax lx
    have one : Single t x p := ⟨⟨sole.1,ax⟩,fun i hi => sole.2 i hi.1⟩
    exact ⟨size x p,third x p,nonzero ax.1,(single_cap xs one lx).mp accepted,
      split_mass _ _,h⟩
  · rintro ⟨s,z,nz,small,_,rfl⟩
    exact (spur_interval _ xs sole unit am l nz).mpr small

/-! A finite cover of the remaining extra poses. A single full-size
    hit is encoded twice. For two different bad pairs one entry from
    each list suffices. No choice of a witness changes the uniqueness
    of the mass triple determined by a given code. -/

def Apart (K : Faces A → Prop) (t : Faces A) (x : Mass R) : Prop :=
  Multiple t x ∨ ∃ i, Single t x i ∧ ¬ ∃ u, Anchor K t i u

abbrev Key (R : Type) [Scalar R] := Pair × Entry R

def keys (xs : Pair → List (Entry R)) : List (Key R) :=
  [Pair.ve,.vf,.ef].bind fun i => (xs i).map fun a => (i,a)

def Identifies (x : Mass R) (i j : Key R) : Prop :=
  Active x i.1 ∧ Active x j.1 ∧ Along x i.1 i.2 ∧ Along x j.1 j.2 ∧
    (i.1 = j.1 → size x i.1 = total x)

omit [SizeOrder R] in
theorem mem_keys {xs : Pair → List (Entry R)} (h : a ∈ xs p) :
    (p,a) ∈ keys xs := by
  apply List.mem_bind.mpr
  exact ⟨p,by cases p <;> simp,List.mem_map.mpr ⟨a,h,rfl⟩⟩

omit [SizeOrder R] in
theorem key_unique {i j : Key R} (h : Identifies x i j) (g : Identifies y i j)
    (norm : total x = total y) : x = y := by
  obtain ⟨hi,hj,ha,hb,hs⟩ := h
  obtain ⟨_,_,ga,gb,gs⟩ := g
  by_cases eq : i.1 = j.1
  · exact same_size hi (fixed_ratio i.2.nz ha ga)
      ((hs eq).trans (norm.trans (gs eq).symm)) norm
  · exact two_planes hi hj eq i.2.nz j.2.nz ha ga hb gb norm

theorem certified {xs : Pair → List (Entry R)} (kt : Full x → K t)
    (iso : Apart K t x) (ok : Accepts xs t x) :
    ∃ i ∈ keys xs, ∃ j ∈ keys xs, Identifies x i j := by
  rcases iso with ⟨p,q,diff,hp,hq⟩|⟨p,s,no⟩
  · obtain ⟨a,ha,l,_⟩ := ok p hp
    obtain ⟨b,hb,m,_⟩ := ok q hq
    exact ⟨_,mem_keys ha,_,mem_keys hb,hp.2,hq.2,l,m,fun e => False.elim (diff e)⟩
  · obtain ⟨a,ha,l,_⟩ := ok p s.1
    exact ⟨_,mem_keys ha,_,mem_keys ha,s.1.2,s.1.2,l,l,fun _ => missing_full_size kt s no⟩

open Classical in
/-- A noncomputable decoder suffices for finiteness. Failed codes may
    contribute arbitrary entries. The checker uses explicit fractions. -/
noncomputable def decode (budget : R) (i j : Key R) : Mass R :=
  if h : ∃ z, Identifies z i j ∧ total z = budget then Classical.choose h
  else ⟨0,0,0⟩

omit [SizeOrder R] in
theorem decode_key {budget : R} {i j : Key R} (id : Identifies x i j)
    (norm : total x = budget) : decode budget i j = x := by
  unfold decode
  split
  · rename_i h
    obtain ⟨g,n⟩ := Classical.choose_spec h
    exact key_unique g id (n.trans norm.symm)
  · exact False.elim (by rename_i h; exact h ⟨x,id,norm⟩)

noncomputable def candidates (labels : List (Faces A)) (budget : R)
    (table : Faces A → Pair → List (Entry R)) : List (Faces A × Mass R) :=
  labels.bind fun t =>
    (keys (table t)).bind fun i =>
      (keys (table t)).map fun j => (t,decode budget i j)

theorem finite_apart {labels : List (Faces A)} {budget : R}
    {table : Faces A → Pair → List (Entry R)} (known : t ∈ labels)
    (norm : total x = budget) (kt : Full x → K t)
    (iso : Apart K t x) (ok : Accepts (table t) t x) :
    (t,x) ∈ candidates labels budget table := by
  obtain ⟨i,hi,j,hj,h⟩ := certified kt iso ok
  unfold candidates
  apply List.mem_bind.mpr
  refine ⟨t,known,List.mem_bind.mpr ⟨i,hi,List.mem_map.mpr ⟨j,hj,?_⟩⟩⟩
  exact congrArg (fun z => (t,z)) (decode_key h norm)

/-! Conditional result for the five-mover variant. The second edge
    selector is assumed to exclude both types of bad edge pairing. -/

omit [SizeOrder R] in
theorem no_middle (h : Sole t .vf) : False :=
  no_edge (e := t.e) h.1
    (Classical.byContradiction (fun ne => absurd (h.2 .ve ne) (by decide)))
    (Classical.byContradiction (fun ne => absurd (h.2 .ef ne) (by decide)))

omit [SizeOrder R] in
theorem edge_protected (protect : ∀ i, Extra t x i → i = .vf)
    (extra : Extra t x p) :
    p = .vf ∧ Single t x .vf ∧ x.e = 0 ∧ size x .vf = total x := by
  have eq := protect p extra
  have one : Single t x .vf := ⟨eq ▸ extra,fun i h => (protect i h).symm⟩
  have zero : x.e = 0 := Classical.byContradiction (fun h =>
    no_middle (single_full one ((full_iff x .vf).mpr ⟨one.1.2,h⟩)))
  have endpt := split_mass x .vf
  rw [show third x .vf = x.e by rfl,zero,right] at endpt
  exact ⟨eq,one,zero,endpt⟩

theorem five_iff (xs : Pair → List (Entry R))
    (protect : ∀ i, Extra t x i → i = .vf) (extra : Extra t x p)
    (l : Along x .vf a) (upper : ∀ b ∈ xs .vf, b.cap ≤ total x) :
    Accepts xs t x ↔ cap a (xs .vf) = total x := by
  have one := (edge_protected protect extra).2.1
  apply no_neighbor_cap (K := fun _ => True) xs (fun _ => True.intro) one _ l upper
  rintro ⟨_,h⟩
  exact no_middle h.2.1

/-! Putting the two finite lists together. The lookup for an entry
    depends only on the labels of its two participating colors. -/

abbrev Arm (A R : Type) [Scalar R] := Faces A × Key R

variable {table : Faces A → Pair → List (Entry R)}

def arms (labels : List (Faces A)) (table : Faces A → Pair → List (Entry R)) :
    List (Arm A R) :=
  labels.bind fun u => (keys (table u)).map fun i => (u,i)

def LocalTable (table : Faces A → Pair → List (Entry R)) :=
  ∀ t u p, Agree t u p → table t p = table u p

def OnArm (K : Faces A → Prop) (table : Faces A → Pair → List (Entry R))
    (t : Faces A) (x : Mass R) (arm : Arm A R) : Prop :=
  K arm.1 ∧ Sole arm.1 arm.2.1 ∧ Visible t arm.1 x ∧ Active x arm.2.1 ∧
  Along x arm.2.1 arm.2.2 ∧ size x arm.2.1 ≤ cap arm.2.2 (table arm.1 arm.2.1)

theorem arm_sound {arm : Arm A R} (shared : LocalTable table)
    (h : OnArm K table t x arm) : Accepts (table t) t x := by
  rcases arm with ⟨u,p,a⟩
  rcases h with ⟨_,sole,vis,ax,line,small⟩
  have one : Single u x p := ⟨⟨sole.1,ax⟩,fun i e => sole.2 i e.1⟩
  have orig := visible_single (t := u) (u := t)
    (fun i hi => agree_symm (vis i hi)) one
  rw [single_cap _ orig line,shared t u p (vis p ax)]
  exact small

theorem arm_overlap {arm arm' : Arm A R} (h : OnArm K table t x arm)
    (g : OnArm K table t x arm') :
    arm.1 = arm'.1 ∧ arm.2.1 = arm'.2.1 ∧ Aligned arm.2.2 arm'.2.2 := by
  rcases arm with ⟨u,p,a⟩
  rcases arm' with ⟨v,q,b⟩
  rcases h with ⟨_,su,vu,ap,la,_⟩
  rcases g with ⟨_,sv,vv,aq,lb,_⟩
  obtain ⟨e,l⟩ := spur_disjoint su sv ap aq
    (fun i hi => agree_trans (agree_symm (vu i hi)) (vv i hi))
  cases e
  exact ⟨l,rfl,(same_line ap la).mp lb⟩

theorem finite_cover {labels : List (Faces A)} {budget : R}
    (shared : LocalTable table) (listed : ∀ u, K u → u ∈ labels)
    (known : t ∈ labels) (norm : total x = budget)
    (kt : Full x → K t) (ok : Accepts (table t) t x) :
    (∀ i, ¬ Extra t x i) ∨
    (∃ arm ∈ arms labels table, OnArm K table t x arm) ∨
    (Apart K t x ∧ (t,x) ∈ candidates labels budget table) := by
  rcases classify kt with registered|⟨i,u,single,base,vis⟩|⟨i,single,no,_⟩|⟨many,_⟩
  · exact Or.inl registered
  · obtain ⟨a,ha,line,_⟩ := ok i single.1
    have same := shared t u i base.2.2
    have small := (single_cap _ single line).mp ok
    rw [same] at ha small
    right
    left
    refine ⟨(u,i,a),?_,base.1,base.2.1,vis,single.1.2,line,small⟩
    exact List.mem_bind.mpr ⟨u,listed u base.1,List.mem_map.mpr
      ⟨(i,a),mem_keys ha,rfl⟩⟩
  · have iso : Apart K t x := Or.inr ⟨i,single,no⟩
    exact Or.inr (Or.inr ⟨iso,finite_apart known norm kt iso ok⟩)
  · have iso : Apart K t x := Or.inl many
    exact Or.inr (Or.inr ⟨iso,finite_apart known norm kt iso ok⟩)

open Classical in
noncomputable def separate (K : Faces A → Prop) (labels : List (Faces A)) (budget : R)
    (table : Faces A → Pair → List (Entry R)) : List (Faces A × Mass R) :=
  (candidates labels budget table).filter fun z =>
    decide (total z.2 = budget ∧ (Full z.2 → K z.1) ∧ Apart K z.1 z.2 ∧
      Accepts (table z.1) z.1 z.2)

theorem outside_arms {arm : Arm A R}
    (h : OnArm K table t x arm) (iso : Apart K t x) : False := by
  rcases arm with ⟨u,p,a⟩
  rcases h with ⟨ku,sole,vis,_⟩
  rcases iso with many|⟨i,s,no⟩
  · exact multiple_disjoint many vis sole
  · exact missing_disjoint s no ku vis sole

theorem decomposition_iff {labels : List (Faces A)} {budget : R}
    (shared : LocalTable table) (listed : ∀ u, K u → u ∈ labels)
    (known : t ∈ labels) (norm : total x = budget) (kt : Full x → K t) :
    Accepts (table t) t x ↔
      (∀ i, ¬ Extra t x i) ∨
      (∃ arm ∈ arms labels table, OnArm K table t x arm) ∨
      (t,x) ∈ separate K labels budget table := by
  simp only [separate,List.mem_filter,decide_eq_true_eq]
  constructor
  · intro ok
    rcases finite_cover shared listed known norm kt ok with home|spur|⟨iso,m⟩
    · exact Or.inl home
    · exact Or.inr (Or.inl spur)
    · exact Or.inr (Or.inr ⟨m,norm,kt,iso,ok⟩)
  · rintro (home|⟨_,_,h⟩|⟨_,_,_,_,ok⟩)
    · exact fun i extra => False.elim (home i extra)
    · exact arm_sound shared h
    · exact ok

end FourSpurs
