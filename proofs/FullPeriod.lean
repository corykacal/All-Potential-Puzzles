/-!
Full grid obstruction for three-pass readouts.
Check after ThreePass.lean and SinglePeriod.lean.
-/

namespace FullPeriod
open ThreePass ThreePass.Group SinglePeriod

variable {G A : Type} [Group G]

/-- The same return times follow from equality of the two ranges.
    This uses no cardinality assumption on the surrounding type. -/
def Determined (f : Nat → A) :=
  ∀ i j, f (i+1) = f (j+1) ↔ f i = f j

theorem det_repeat {f : Nat → A} (h : Determined f) (i p : Nat) :
    f (i+p) = f i ↔ Period f p := by
  have eq (n : Nat) : f (n+p) = f n ↔ f p = f 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_add,h,ih]
  exact ⟨fun e n => (eq n).mpr ((eq i).mp e),fun per => per i⟩

theorem det_phase {f : Nat → A} {p : Nat} (h : Determined f) (best : Least f p)
    (i j : Nat) : f i = f j ↔ i % p = j % p := by
  have read (n : Nat) : f n = f (n % p) := by
    have eq := period_multiple best.2.1 (n / p) (n % p)
    rw [Nat.mod_add_div] at eq
    exact eq
  have unique (a b : Nat) (lt : a < b) (top : b < p) (eq : f b = f a) : False := by
    have per := (det_repeat h a (b-a)).mp (by rw [Nat.add_sub_of_le (Nat.le_of_lt lt),eq])
    have := best.2.2 (b-a) (by omega) per
    omega
  rw [read i,read j]
  constructor
  · intro same
    by_cases lt : i % p < j % p
    · exact False.elim (unique _ _ lt (Nat.mod_lt j best.1) same.symm)
    by_cases gt : j % p < i % p
    · exact False.elim (unique _ _ gt (Nat.mod_lt i best.1) same)
    omega
  exact congrArg f

def values (f : Nat → A) (n : Nat) := (List.range n).map f

theorem values_distinct {f : Nat → A} {p : Nat} (h : Determined f) (best : Least f p) :
    (values f p).Nodup := by
  refine image_local (List.nodup_range _) _ ?_
  intro i j hi hj eq
  have same := (det_phase h best i j).mp eq
  rwa [Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt (List.mem_range.mp hj)] at same

theorem values_mem {f : Nat → A} {p : Nat} (h : Determined f) (best : Least f p)
    (i : Nat) : f i ∈ values f p :=
  List.mem_map.mpr ⟨i%p,List.mem_range.mpr (Nat.mod_lt _ best.1),
    (det_phase h best _ _).mpr (Nat.mod_eq_of_lt (Nat.mod_lt _ best.1))⟩

theorem shorter {f g : Nat → A} {p q : Nat} (h : Determined f) (best : Least f p)
    (k : Determined g) (least : Least g q) (inside : ∀ i, ∃ j, f i = g j) :
    p ≤ q := by
  by_cases le : p ≤ q
  · exact le
  have distinct : (values f q).Nodup := by
    refine image_local (List.nodup_range _) _ ?_
    intro i j hi hj eq
    have same := (det_phase h best i j).mp eq
    have a := List.mem_range.mp hi
    have b := List.mem_range.mp hj
    rwa [Nat.mod_eq_of_lt (by omega : i < p),Nat.mod_eq_of_lt (by omega : j < p)] at same
  have fs : ∀ i, f i ∈ values g q := by
    intro i
    obtain ⟨j,eq⟩ := inside i
    rw [eq]
    exact values_mem k least j
  have perm : (values g q).Perm (values f q) := by
    refine equal_pool distinct (by simp [values]) ?_
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact fs i
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (fs q))
  have lt := List.mem_range.mp hi
  have same := (det_phase h best i q).mp eq
  rw [Nat.mod_eq_of_lt (by omega : i < p),Nat.mod_eq_of_lt (by omega : q < p)] at same
  omega

theorem common_phase {f g : Nat → A} {p : Nat} (pos : 0 < p)
    (h : Determined f) (k : Determined g) (hf : Period f p) (hg : Period g p)
    (fg : ∀ i, ∃ j, f i = g j) (gf : ∀ i, ∃ j, g i = f j) (i j : Nat) :
    f i = f j ↔ g i = g j := by
  obtain ⟨a,fa,_⟩ := first_period pos hf
  obtain ⟨b,gb,_⟩ := first_period pos hg
  have eq := Nat.le_antisymm (shorter h fa k gb fg) (shorter k gb h fa gf)
  rw [det_phase h fa,det_phase k gb,eq]

def psi (X : G) (q : G × G) := inv q.2 * R X q.1

theorem psi_step (X Z : G) (q : G × G) :
    psi X (step X Z q) = S Z (psi X q) * inv (defect X Z) := by
  simp only [psi,step,S,R,conjugate,flip_mul,twice,assoc,push,pull,linv,rinv,left,right]

theorem rs (X Z a : G) :
    R X (S Z a) = defect X Z * S Z (R X a) * inv (defect X Z) := by
  simp only [R,S,defect,conjugate,flip_mul,twice,assoc,pull,push]

variable {H : List G} {X Y Z : G}

structure Full (H : List G) (X Y Z : G) : Prop where
  closed : Closed H
  listed : ∀ n, F X Y Z n ∈ H
  all : ∀ {q}, q ∈ grid H H → ∃ i, pair (F X Y Z) i = q
  period : ∃ p, 0 < p ∧ Period (F X Y Z) p

theorem from_top (closed : Closed H) (listed : ∀ n, F X Y Z n ∈ H)
    (best : Least (F X Y Z) (H.length * H.length)) : Full H X Y Z := by
  refine ⟨closed,listed,?_,⟨_,best.1,best.2.1⟩⟩
  intro q hq
  have perm := complete (F_reversible X Y Z) best H listed rfl
  obtain ⟨i,_,same⟩ := in_block.mp (perm.mem_iff.mp hq)
  exact ⟨i,same⟩

theorem R_mul (x a b : G) : R x (a*b) = R x a * R x b := by
  simp only [R,conjugate,assoc,push]

theorem S_mul (x a b : G) : S x (a*b) = S x a * S x b := by
  simp only [S,assoc,pull]

theorem S_inv (x a : G) : S x (inv a) = inv (S x a) := by
  simp only [S,flip_mul,twice,assoc]

theorem R_inv (x a : G) : R x (inv a) = inv (R x a) := by
  simp only [R,conjugate,flip_mul,twice,assoc]

theorem R_one (x : G) : R x 1 = 1 := by rw [R,conjugate,right,rinv]
theorem S_one (x : G) : S x 1 = 1 := by rw [S,right,linv]
theorem inv_one : inv (1 : G) = 1 := invert (left 1)

namespace Full

variable (h : Full H X Y Z)
include h

theorem available {a b : G} (ha : a ∈ H) (hb : b ∈ H) : W X Z a b ∈ H := by
  obtain ⟨i,eq⟩ := h.all ((in_grid _ _).mpr ⟨ha,hb⟩)
  rw [W,← eq,← recurrence]
  exact h.listed (i+2)

theorem column {b : G} (hb : b ∈ H) : H.Perm (H.map (fun a => W X Z a b)) :=
  permute h.closed.unique _ (W_inj _ _ _) (fun _ ha => h.available ha hb)

theorem diagonal {a : G} (ha : a ∈ H) : R X a * S Z a ∈ H := by
  obtain ⟨t,ht,eq⟩ := List.mem_map.mp ((h.column h.closed.one).mem_iff.mp h.closed.one)
  have same (b : G) : W X Z t b = R X b * (defect X Z * S Z (R X (inv t))) * S Z b := by
    simp only [W,step,assoc]
  rw [same,R_one,S_one,left,right] at eq
  have ok := h.available ht ha
  rw [same,eq,right] at ok
  exact ok

theorem fg (n : Nat) : ∃ j, phi Z (pair (F X Y Z) n) = psi X (pair (F X Y Z) j) := by
  obtain ⟨j,eq⟩ := h.all ((in_grid _ _).mpr ⟨h.listed n,
    h.closed.mul (h.diagonal (h.listed n)) (h.closed.inverse (h.listed (n+1)))⟩)
  refine ⟨j,?_⟩
  rw [eq]
  simp only [pair,phi,psi,U,S_inv,flip_mul,twice,assoc,linv,right]

theorem gf (n : Nat) : ∃ j, psi X (pair (F X Y Z) n) = phi Z (pair (F X Y Z) j) := by
  obtain ⟨j,eq⟩ := h.all ((in_grid _ _).mpr ⟨h.listed n,
    h.closed.mul (h.closed.inverse (h.listed (n+1))) (h.diagonal (h.listed n))⟩)
  refine ⟨j,?_⟩
  rw [eq]
  simp only [pair,phi,psi,U,S_inv,assoc,rinv,right]

theorem same {q r : G × G} (hq : q ∈ grid H H) (hr : r ∈ grid H H) :
    phi Z q = phi Z r ↔ psi X q = psi X r := by
  obtain ⟨i,rfl⟩ := h.all hq
  obtain ⟨j,rfl⟩ := h.all hr
  obtain ⟨p,pos,period⟩ := h.period
  have per (n : Nat) : pair (F X Y Z) (n+p) = pair (F X Y Z) n :=
    (repeat_iff (F_reversible _ _ _) n p).mpr period
  refine common_phase (f := fun n => phi Z (pair (F X Y Z) n))
    (g := fun n => psi X (pair (F X Y Z) n)) pos ?_ ?_
    (fun n => congrArg _ (per n)) (fun n => congrArg _ (per n)) h.fg h.gf i j
  · intro a b
    simp only [recurrence,phi_step]
    exact ⟨affine_inj _ _ _ _,congrArg _⟩
  intro a b
  simp only [recurrence,psi_step]
  exact ⟨fun e => cancel_left (cancel_right (cancel_right e)),fun e => by rw [e]⟩

theorem image_iff {a : G} (ha : a ∈ H) : S Z a ∈ H ↔ R X a ∈ H := by
  constructor
  · intro sa
    simpa only [assoc,rinv,right] using h.closed.mul (h.diagonal ha) (h.closed.inverse sa)
  intro ra
  simpa only [← assoc,linv,left] using h.closed.mul (h.closed.inverse ra) (h.diagonal ha)

theorem sr_mem {a : G} (ha : a ∈ H) : S Z (R X a) ∈ H := by
  have d : defect X Z ∈ H := by
    simpa only [W,step,inv_one,R_one,S_one,left,right] using
      h.available h.closed.one h.closed.one
  have ok : defect X Z * S Z (R X a) ∈ H := by
    simpa only [W,step,twice,R_one,S_one,left,right] using
      h.available (h.closed.inverse ha) h.closed.one
  simpa only [push] using h.closed.mul (h.closed.inverse d) ok

theorem normalizes {a t : G} (ha : a ∈ H) (ht : t ∈ H) :
    R X a * t * inv (R X a) ∈ H := by
  obtain ⟨x,hx,ex⟩ := List.mem_map.mp ((h.column h.closed.one).mem_iff.mp ht)
  obtain ⟨y,hy,ey⟩ := List.mem_map.mp ((h.column h.closed.one).mem_iff.mp h.closed.one)
  have e := ratio X Z x y 1 a
  rw [right,ex,ey,inv_one,right] at e
  rw [← e]
  exact h.closed.mul (h.available hx ha) (h.closed.inverse (h.available hy ha))

end Full

def Kernel (H : List G) (X a : G) := a ∈ H ∧ R X a ∈ H
def comm (a b : G) := a * b * inv a * inv b

namespace Full

variable (h : Full H X Y Z)
include h

theorem preserved {a : G} (ha : Kernel H X a) : Kernel H X (R X a) :=
  ⟨ha.2,(h.image_iff ha.2).mp (h.sr_mem ha.1)⟩

theorem coincide {a : G} (ha : Kernel H X a) : R X a = S Z a := by
  have sa := (h.image_iff ha.1).mpr ha.2
  have e := (h.same ((in_grid _ _).mpr ⟨ha.1,sa⟩)
    ((in_grid _ _).mpr ⟨h.closed.one,h.closed.one⟩)).mp
      (by simp only [phi,U,S_inv,rinv,S_one,inv_one,left])
  simp only [psi,inv_one,R_one,left] at e
  exact (invert e).symm.trans (twice _)

theorem central {a b : G} (ha : Kernel H X a) (hb : b ∈ H) : a*b = b*a := by
  have sa := (h.image_iff ha.1).mpr ha.2
  have e := (h.same ((in_grid _ _).mpr ⟨h.closed.mul hb ha.1,sa⟩)
    ((in_grid _ _).mpr ⟨hb,h.closed.one⟩)).mp
      (by simp only [phi,U,flip_mul,S_mul,S_inv,assoc,pull,left])
  simp only [psi,← h.coincide ha,inv_one,left] at e
  have eq := congrArg (fun x => R X a * x) e
  simp only [pull,← R_mul] at eq
  exact inj_conj X eq.symm

theorem central_image {a b : G} (ha : Kernel H X a) (hb : b ∈ H) : R X a*b = b*R X a :=
  h.central (h.preserved ha) hb

theorem comm_mem {a b : G} (ha : a ∈ H) (hb : b ∈ H) : Kernel H X (comm a b) := by
  refine ⟨h.closed.mul (h.closed.mul (h.closed.mul ha hb) (h.closed.inverse ha))
      (h.closed.inverse hb),?_⟩
  have l : R X a * R X b * (S Z a * S Z b) ∈ H := by
    rw [← R_mul,← S_mul]
    exact h.diagonal (h.closed.mul ha hb)
  have r : R X b * R X a * (S Z a * S Z b) ∈ H := by
    simpa only [assoc,push] using
      h.closed.mul (h.normalizes hb (h.diagonal ha)) (h.diagonal hb)
  simpa only [comm,R_mul,R_inv,flip_mul,assoc,pull] using h.closed.mul l (h.closed.inverse r)

theorem class_two {a b c : G} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) :
    comm a b * c = c * comm a b := h.central (h.comm_mem ha hb) hc

end Full

/-! The case of a normalized table with R(H) contained in H. -/

def prod : List G → G
  | [] => 1
  | a::l => a * prod l

theorem prod_append (l r : List G) : prod (l ++ r) = prod l * prod r := by
  induction l with
  | nil => simp [prod,left]
  | cons a l ih => rw [List.cons_append,prod,prod,ih,assoc]

theorem prod_perm {l r : List G} (p : l.Perm r)
    (ab : ∀ a, a ∈ l → ∀ b, b ∈ l → a*b = b*a) : prod l = prod r := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    rw [prod,prod,ih (fun _ ha _ hb =>
      ab _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))]
  | swap a b l =>
    have e := ab b (by simp) a (by simp)
    rw [prod,prod,prod,prod,← assoc,e,assoc]
  | trans p _ ih jh =>
    exact (ih ab).trans (jh (fun _ ha _ hb => ab _ (p.mem_iff.mpr ha) _ (p.mem_iff.mpr hb)))

theorem prod_inverse (l : List G) : prod (l.reverse.map inv) = inv (prod l) := by
  induction l with
  | nil => exact inv_one.symm
  | cons a l ih =>
    rw [List.reverse_cons,List.map_append,prod_append,ih,prod,flip_mul]
    simp only [List.map_cons,List.map_nil,prod,right]

theorem prod_square (closed : Closed H) (ab : ∀ a, a ∈ H → ∀ b, b ∈ H → a*b = b*a) :
    prod H * prod H = 1 := by
  have rev : H.Perm H.reverse := List.reverse_perm _ |>.symm
  have perm := permute closed.unique inv (fun _ _ e => inj_inv e) (fun _ ha => closed.inverse ha)
  have eq := prod_perm (perm.trans (rev.map inv)) ab
  rw [prod_inverse] at eq
  exact (congrArg (fun t => t * prod H) eq).trans (linv _)

def segment (g : Nat → G) (r : Nat) : Nat → List G
  | 0 => []
  | n+1 => g r :: segment g (r+1) n

omit [Group G] in
theorem segment_append (g : Nat → G) (r n k : Nat) :
    segment g r (n+k) = segment g r n ++ segment g (r+n) k := by
  induction n generalizing r with
  | zero => simp [segment]
  | succ n ih =>
    rw [Nat.succ_add,segment,segment,ih,List.cons_append,show r+1+n = r+(n+1) by omega]

omit [Group G] in
theorem segment_values (g : Nat → G) (q : Nat) : segment g 0 q = values g q := by
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [segment_append,ih,values,values,List.range_succ,List.map_append]
    simp only [segment,List.map_cons,List.map_nil,Nat.zero_add]

def gradients (X Y Z : G) (n : Nat) := phi Z (pair (F X Y Z) n)

theorem grad_det (X Y Z : G) : Determined (gradients X Y Z) := by
  intro i j
  simp only [gradients,recurrence,phi_step]
  exact ⟨affine_inj _ _ _ _,congrArg _⟩

theorem grad_add {X D : G} {g : Nat → G} (go : ∀ i, g (i+1) = R X (g i) * D)
    (z : g 0 = 1) (i k : Nat) :
    g (i+k) = orbit X (g i) k * g k := by
  induction k with
  | zero => rw [z,right]; rfl
  | succ k ih =>
    rw [Nat.add_succ,go,ih,R_mul,go k,orbit,assoc]

theorem segment_cancel {X D : G} {g : Nat → G} (go : ∀ i, g (i+1) = R X (g i) * D)
    (z : g 0 = 1)
    {f : Nat → G} (base : f 0 = 1) (follow : ∀ i, f (i+1) = g i * R X (f i))
    (r n : Nat) (stop : g (n+r) = 1) :
    orbit X (f (n+1)) r = prod ((segment (g) r (n+1)).map inv) := by
  have roll (a : G) (i : Nat) : orbit X (R X a) i = orbit X a (i+1) :=
    orbit_commute X a 1 i
  have one (i : Nat) : orbit X (1 : G) i = 1 := by
    simp only [orbit_formula,conjugate,right,rinv]
  induction n generalizing r with
  | zero =>
    rw [Nat.zero_add] at stop
    have first : f 1 = 1 := by
      rw [follow 0,z,base,R_one,left]
    simp only [segment,List.map_cons,List.map_nil,prod,first,one,stop,inv_one,left]
  | succ n ih =>
    rw [Nat.succ_add] at stop
    have v : orbit X (g (n+1)) r = inv (g r) := by
      apply cancel_right (z := g r)
      rw [← grad_add go z,linv]
      rwa [Nat.succ_add]
    rw [follow (n+1),orbit_mul,v,roll,ih (r+1) stop]
    rfl

theorem enumerate {f : Nat → G} (h : Determined f) (closed : Closed H)
    (onto : ∀ a, a ∈ H → ∃ n, f n = a) (inside : ∀ n, f n ∈ H)
    {p : Nat} (pos : 0 < p) (per : Period f p) :
    Period f H.length ∧ H.Perm (values f H.length) := by
  obtain ⟨q,best,_⟩ := first_period pos per
  have le : q ≤ H.length := by
    by_cases ok : q ≤ H.length
    · exact ok
    have nodup : (values f H.length).Nodup := by
      refine image_local (List.nodup_range _) _ ?_
      intro a b ha hb eq
      have same := (det_phase h best a b).mp eq
      have a' := List.mem_range.mp ha
      have b' := List.mem_range.mp hb
      rwa [Nat.mod_eq_of_lt (by omega : a < q),Nat.mod_eq_of_lt (by omega : b < q)] at same
    have perm : H.Perm (values f H.length) := by
      refine equal_pool nodup (by simp [values]) ?_
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact inside i
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (inside H.length))
    have lt := List.mem_range.mp hi
    have same := (det_phase h best i H.length).mp eq
    rw [Nat.mod_eq_of_lt (by omega : i < q),Nat.mod_eq_of_lt (by omega : H.length < q)] at same
    omega
  have perm : H.Perm (values f H.length) := by
    apply List.Perm.symm
    refine equal_pool closed.unique (by simp [values]) ?_
    intro a ha
    obtain ⟨i,rfl⟩ := onto a ha
    exact List.mem_map.mpr ⟨i % q,List.mem_range.mpr (Nat.lt_of_lt_of_le
      (Nat.mod_lt _ best.1) le),(det_phase h best _ _).mpr (Nat.mod_eq_of_lt (Nat.mod_lt _ best.1))⟩
  have eq : q = H.length := by
    by_cases same : q = H.length
    · exact same
    have nd := perm.nodup closed.unique
    have bad : (f 0) ∈ values f q := values_mem h best 0
    have eq := best.2.1 0
    rw [Nat.zero_add] at eq
    have unique : (values f (q+1)).Nodup := by
      have cut : List.Sublist (List.range (q+1)) (List.range H.length) := List.range_sublist.mpr (by omega)
      exact nd.sublist (cut.map _)
    rw [values,List.range_succ,List.map_append,List.map_cons,List.map_nil,eq] at unique
    have rot := List.perm_append_comm.nodup unique
    exact False.elim ((List.nodup_cons.mp rot).1 bad)
  subst q
  exact ⟨best.2.1,perm⟩

omit [Group G] in
theorem segment_period {g : Nat → G} {p : Nat} (per : Period g p) (r n : Nat) :
    segment g (r+p) n = segment g r n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [segment,segment,per,Nat.add_right_comm r p 1,ih]

theorem no_full_invariant (h : Full H X Y Z) (stable : ∀ a, a ∈ H → R X a ∈ H)
    (many : 2 < H.length) (best : Least (F X Y Z) (H.length * H.length)) : False := by
  let N := H.length
  have ab : ∀ a, a ∈ H → ∀ b, b ∈ H → a*b = b*a :=
    fun _ ha _ hb => h.central ⟨ha,stable _ ha⟩ hb
  obtain ⟨s,start⟩ := h.all ((in_grid _ _).mpr ⟨h.closed.one,h.closed.one⟩)
  let f := fun i => F X Y Z (s+i)
  let g := fun i => gradients X Y Z (s+i)
  have base : f 0 = 1 := congrArg Prod.fst start
  have zero : g 0 = 1 := by
    dsimp only [g,gradients,Nat.add_zero]
    rw [start]
    simp only [phi,U,inv_one,S_one,left]
  have go (n : Nat) : g (n+1) = R X (g n) * defect X Z := U_step X Y Z (s+n)
  have follow (n : Nat) : f (n+1) = g n * R X (f n) := by
    have ha := h.listed (s+n)
    rw [h.coincide (a := f n) ⟨ha,stable _ ha⟩]
    exact (U_solve _ _ _).symm
  have inside (n : Nat) : g n ∈ H :=
    h.closed.mul (h.listed (s+n+1)) ((h.image_iff (h.closed.inverse (h.listed (s+n)))).mpr
      (stable _ (h.closed.inverse (h.listed (s+n)))))
  have onto (a : G) (ha : a ∈ H) : ∃ n, g n = a := by
    obtain ⟨i,eq⟩ := h.all ((in_grid _ _).mpr ⟨h.closed.one,ha⟩)
    have more := period_multiple best.2.1 s
    have pos := best.1
    have le : s ≤ i + N*N*s := Nat.le_trans (show s ≤ N*N*s by simpa using Nat.mul_le_mul_right s (show 1 ≤ N*N from pos)) (Nat.le_add_left _ _)
    refine ⟨(i+N*N*s)-s,?_⟩
    dsimp only [g,gradients]
    rw [Nat.add_sub_of_le le,(repeat_iff (F_reversible _ _ _) i _).mpr more,eq]
    simp only [phi,U,inv_one,S_one,right]
  have det : Determined g := fun i j => grad_det X Y Z (s+i) (s+j)
  have per : Period g (N*N) := by
    intro i
    dsimp only [g,gradients]
    rw [← Nat.add_assoc,(repeat_iff (F_reversible _ _ _) (s+i) _).mpr best.2.1]
  obtain ⟨cycle,perm⟩ := enumerate det h.closed onto inside best.1 per
  have stop : g (N+N) = 1 := by
    have hit : g N = 1 := by simpa only [Nat.zero_add,zero] using cycle 0
    rw [cycle,hit]
  have cancel := segment_cancel go zero base follow 0 (N+N) stop
  have eq : segment g 0 (N+N+1) = (values g N ++ values g N) ++ [1] := by
    rw [segment_append,segment_append g 0 N N,segment_period cycle,segment_values]
    simp only [segment,Nat.zero_add,stop]
  have invperm := permute h.closed.unique inv (fun _ _ e => inj_inv e)
      (fun _ ha => h.closed.inverse ha)
  have e := prod_perm (invperm.trans (perm.map inv)) ab
  have done : f (N+N+1) = 1 := by
    rw [eq,List.map_append,List.map_append,prod_append,prod_append,← e,
        prod_square h.closed ab] at cancel
    simpa only [orbit,List.map_cons,List.map_nil,prod,inv_one,left] using cancel
  have prev : f (N+N) = 1 := by
    rw [follow,stop,left] at done
    exact inj_conj X (done.trans (R_one X).symm)
  have ret : pair (F X Y Z) (s+(N+N)) = pair (F X Y Z) s :=
    by rw [start]; exact Prod.ext prev done
  have le := best.2.2 (N+N) (by dsimp [N]; omega)
    ((repeat_iff (F_reversible _ _ _) s _).mp ret)
  have lt := Nat.mul_lt_mul_of_pos_right many (show 0 < H.length by omega)
  dsimp [N] at le
  omega

/-- Either obstruction suffices. The still open case in this file is
    a proper kernel with central commutators. -/
def Obstruction (H : List G) (X Z : G) :=
  (∀ a, a ∈ H → R X a ∈ H) ∨
  (∀ a, a ∈ H → S Z a ∈ H) ∨
  (∃ a b c, a ∈ H ∧ b ∈ H ∧ c ∈ H ∧ comm a b * c ≠ c * comm a b)

theorem strict_bound (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, F X Y Z n ∈ H) (obs : Obstruction H X Z) :
    ∃ p, Least (F X Y Z) p ∧ p + 1 ≤ H.length * H.length := by
  obtain ⟨p,best,le⟩ := F_bound X Y Z H listed
  refine ⟨p,best,?_⟩
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · subst p
    have full := from_top closed listed best
    exfalso
    rcases obs with stable | stable | ⟨a,b,c,ha,hb,hc,ne⟩
    · exact no_full_invariant full stable many best
    · exact no_full_invariant full (fun a ha => (full.image_iff ha).mp (stable a ha)) many best
    exact ne (full.class_two ha hb hc)
  omega

theorem noncentral_bound (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, F X Y Z n ∈ H)
    {a b c : G} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ne : comm a b * c ≠ c * comm a b) :
    ∃ p, Least (F X Y Z) p ∧ p + 2 ≤ H.length * H.length := by
  obtain ⟨p,best,le⟩ := strict_bound closed many listed
    (Or.inr (Or.inr ⟨a,b,c,ha,hb,hc,ne⟩))
  refine ⟨p,best,?_⟩
  rcases Nat.eq_or_lt_of_le le with eq | lt
  · obtain ⟨_,_,small,_⟩ := one_hole_elementary closed many listed best eq
    have mem := closed.mul (closed.mul (closed.mul ha hb) (closed.inverse ha))
      (closed.inverse hb)
    exact False.elim (ne (small.2.2.1 _ _ mem hc))
  omega

theorem invariant_bound (closed : Closed H) (many : 2 < H.length)
    (listed : ∀ n, F X Y Z n ∈ H)
    (stable : (∀ a, a ∈ H → R X a ∈ H) ∨ (∀ a, a ∈ H → S Z a ∈ H)) :
    ∃ p, Least (F X Y Z) p ∧ p + 2 ≤ H.length * H.length := by
  have obs : Obstruction H X Z := stable.elim Or.inl (fun t => Or.inr (Or.inl t))
  obtain ⟨p,best,le⟩ := strict_bound closed many listed obs
  refine ⟨p,best,?_⟩
  rcases Nat.eq_or_lt_of_le le with top | lt
  · exfalso
    obtain ⟨tail,cut,_⟩ := take_one closed.one
    have len := cut.length_eq
    rw [List.length_cons] at len
    have nd := List.nodup_cons.mp (cut.nodup closed.unique)
    obtain ⟨a,ha,na⟩ := another nd.2 (by omega) 1
    obtain ⟨b,hb,nb⟩ := another nd.2 (by omega) a
    have ma := cut.mem_iff.mpr (List.mem_cons_of_mem _ ha)
    have mb := cut.mem_iff.mpr (List.mem_cons_of_mem _ hb)
    have ne : b ≠ 1 := fun e => nd.1 (e ▸ hb)
    apply ne
    apply trivial_intersection closed listed best top mb
    rcases stable with r | s
    · obtain ⟨m,_,perm⟩ := one_missing (F_reversible _ _ _) best H listed top
      have row {t : G} (ht : t ∈ H) (diff : t ≠ a) : W X Z a t ∈ H := by
        have hit := List.mem_cons.mp (perm.mem_iff.mp ((in_grid a t).mpr ⟨ma,ht⟩))
        obtain ⟨i,_,eq⟩ := in_block.mp (hit.resolve_left (fun e =>
          diff ((congrArg Prod.snd e).trans (congrArg Prod.fst e).symm)))
        rw [W,← eq,← recurrence]
        exact listed (i+2)
      have factor : W X Z a b = R X b * W X Z a 1 * S Z b := by
        simp only [W,step,R_one,S_one,left,right,assoc]
      have ok := row mb nb
      rw [factor] at ok
      simpa only [push] using closed.mul
        (closed.inverse (closed.mul (r b mb) (row closed.one (Ne.symm na)))) ok
    exact s b mb
  omega

end FullPeriod
