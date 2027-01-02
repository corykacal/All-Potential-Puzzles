/-!
Periodic projections and the marked criterion of research/words/power_range.md.

Prepend ThreePass, TapeAction, TapeSupport, TapePeriod and TapeReadout
in order, dropping repeated imports. The fixed formula is W i X Y =
(X^t Y^t (XY)^(-t))^2 at t = 6i+3. All indexes are natural numbers.
No common period across different separating maps is required.
-/
namespace TapeRange

open ThreePass ThreePass.Group TapeAction TapeReadout

variable {A B H G K I : Type} [Group H] [Group G] [Group K]

/-- Finiteness by an exhaustive list. Repeated entries are harmless. -/
def Covered (A : Type) := ∃ xs : List A, ∀ x, x ∈ xs

def Injective (f : A → B) := ∀ x y, f x = f y → x = y

def Hom (f : H → G) := ∀ x y, f (x*y) = f x * f y

def W (X Y : G) (i : Nat) := query X Y (6*i+3)

theorem Hom.unit {f : H → G} (hf : Hom f) : f 1 = 1 := by
  apply cancel_right (z := f 1)
  rw [← hf,left,left]

theorem Hom.inverse {f : H → G} (hf : Hom f) (x : H) : f (inv x) = inv (f x) := by
  apply cancel_right (z := f x)
  rw [← hf,linv,hf.unit,linv]

theorem Hom.pow {f : H → G} (hf : Hom f) (x : H) (n : Nat) :
    f (power x n) = power (f x) n := by
  induction n with
  | zero => exact hf.unit
  | succ n ih => rw [power,hf,ih,power]

theorem Hom.output {f : H → G} (hf : Hom f) (x y : H) (i : Nat) :
    f (W x y i) = W (f x) (f y) i := by
  simp only [W,query,hf.pow,hf.inverse,show ∀ a b, f (a*b) = f a * f b from hf]

/-- A map into a finite group. Surjectivity is unnecessary. -/
structure Projection (H : Type) [Group H] where
  Q : Type
  [grp : Group Q]
  covered : Covered Q
  fn : H → Q
  mult : Hom fn

attribute [instance] Projection.grp

def Residual (H : Type) [Group H] :=
  ∀ x y : H, x ≠ y → ∃ q : Projection H, q.fn x ≠ q.fn y

def Repeats (x : Nat → A) := ∃ n : Nat, 0 < n ∧ ∀ i, x i = x (i%n)

def PeriodicSeparation (h : Nat → H) :=
  ∀ x y : H, x ≠ y →
    ∃ q : Projection H, q.fn x ≠ q.fn y ∧ Repeats (fun i => q.fn (h i))

def Projection.pre (q : Projection G) {f : H → G} (hf : Hom f) : Projection H where
  Q := q.Q
  covered := q.covered
  fn x := q.fn (f x)
  mult := by intro x y; dsimp only; rw [hf,q.mult]

/-! The finite products and permutation groups needed in both directions. -/

theorem Covered.prod (a : Covered A) (b : Covered B) : Covered (A × B) := by
  obtain ⟨xs,ax⟩ := a
  obtain ⟨ys,by'⟩ := b
  refine ⟨xs.bind (fun x => ys.map (fun y => (x,y))),?_⟩
  rintro ⟨x,y⟩
  exact List.mem_bind.mpr ⟨x,ax _,List.mem_map.mpr ⟨y,by' _,rfl⟩⟩

theorem covered_fin (m : Nat) : Covered (Fin (m+1)) := by
  let f := fun i => (⟨i%(m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (m+1))
  refine ⟨(List.range (m+1)).map f,fun i => ?_⟩
  exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,Fin.ext (Nat.mod_eq_of_lt i.isLt)⟩

theorem covered_bool : Covered Bool := by
  exact ⟨[false,true],by intro x; cases x <;> simp⟩

/-- A finite list of maps can exhaust the restrictions to a finite domain.
    This avoids assuming a finite-group library for symmetric groups. -/
theorem tables (a : Covered A) (xs : List A) :
    ∃ fs : List (A → A), ∀ f : A → A, ∃ g ∈ fs, ∀ x ∈ xs, g x = f x := by
  letI := Classical.typeDecidableEq A
  obtain ⟨ys,full⟩ := a
  induction xs with
  | nil => exact ⟨[id],fun _ => ⟨id,by simp,by simp⟩⟩
  | cons x xs ih =>
    obtain ⟨fs,ok⟩ := ih
    let extend := fun (g : A → A) (y : A) (z : A) => if z = x then y else g z
    refine ⟨fs.bind (fun g => ys.map (extend g)),?_⟩
    intro f
    obtain ⟨g,mem,agree⟩ := ok f
    refine ⟨extend g (f x),List.mem_bind.mpr ⟨g,mem,
      List.mem_map.mpr ⟨f x,full _,rfl⟩⟩,?_⟩
    intro z hz
    by_cases same : z = x
    · simp [extend,same]
    exact (if_neg same).trans (agree z ((List.mem_cons.mp hz).resolve_left same))

theorem covered_motion (a : Covered A) : Covered (Motion A) := by
  obtain ⟨xs,full⟩ := a
  obtain ⟨fs,ok⟩ := tables ⟨xs,full⟩ xs
  have pick (f : A → A) : ∃ p : Motion A, ∀ q : Motion A, q.run = f → p = q := by
    by_cases has : ∃ p : Motion A, p.run = f
    · obtain ⟨p,eq⟩ := has
      exact ⟨p,fun q h => TapeAction.ext (congrFun (eq.trans h.symm))⟩
    exact ⟨1,fun q eq => (has ⟨q,eq⟩).elim⟩
  obtain ⟨choose,rule⟩ := Classical.skolem.mp pick
  refine ⟨fs.map choose,fun p => ?_⟩
  obtain ⟨g,mem,agree⟩ := ok p.run
  exact List.mem_map.mpr ⟨g,mem,rule g p (funext (fun x => (agree x (full x)).symm))⟩

theorem covered_control (m : Nat) (a : Covered A) : Covered (Control m A) :=
  covered_motion (((covered_fin m).prod (covered_fin m)).prod (a.prod covered_bool))

/-! Necessity. One collision of three powers gives a common period. -/

theorem collision (a : Covered A) (f : Nat → A) : ∃ i j, i < j ∧ f i = f j := by
  have choose (x : A) : ∃ t, ∀ n, f n = x → f t = x := by
    by_cases yes : ∃ n, f n = x
    · obtain ⟨n,h⟩ := yes
      exact ⟨n,fun _ _ => h⟩
    exact ⟨0,fun n eq => (yes ⟨n,eq⟩).elim⟩
  obtain ⟨pick,hit⟩ := Classical.skolem.mp choose
  have bound (xs : List A) : ∃ n, ∀ x ∈ xs, pick x < n := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons x xs ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨pick x + n + 1,?_⟩
      intro y mem
      rcases List.mem_cons.mp mem with rfl | tail
      · omega
      have := h y tail
      omega
  obtain ⟨xs,full⟩ := a
  obtain ⟨j,large⟩ := bound xs
  exact ⟨pick (f j),j,large _ (full _),hit _ j rfl⟩

theorem period_power {i j : Nat} {x : G} (lt : i < j) (eq : power x i = power x j) :
    power x (j-i) = 1 := by
  apply cancel_left (z := power x i)
  rw [← power_add,show i+(j-i) = j by omega,right,eq]

theorem reduce_power {x : G} {n : Nat} (period : power x n = 1) (k : Nat) :
    power x k = power x (k%n) := by
  have block (d : Nat) : power x (n*d) = 1 := by
    rw [power_mul,period]
    induction d with
    | zero => rfl
    | succ d ih => rw [power,ih,right]
  calc
    power x k = power x (k%n+n*(k/n)) := congrArg _ (Nat.mod_add_div _ _).symm
    _ = _ := by rw [power_add,block,right]

theorem reduce_address {x : G} {n : Nat} (period : power x n = 1) (i : Nat) :
    power x (6*i+3) = power x (6*(i%n)+3) := by
  have addr : (6*i+3)%n = (6*(i%n)+3)%n := by
    rw [Nat.add_mod,Nat.add_mod (6*(i%n)),Nat.mul_mod 6 i,Nat.mul_mod 6 (i%n),Nat.mod_mod]
  rw [reduce_power period (6*i+3),addr,← reduce_power period]

theorem finite_period (a : Covered G) (X Y : G) : Repeats (W X Y) := by
  obtain ⟨i,j,lt,eq⟩ := collision (a.prod (a.prod a))
    (fun k => (power X k,power Y k,power (X*Y) k))
  simp only [Prod.mk.injEq] at eq
  refine ⟨j-i,by omega,?_⟩
  intro k
  unfold W query
  rw [reduce_address (period_power lt eq.1) k,reduce_address (period_power lt eq.2.1) k,
    reduce_address (period_power lt eq.2.2) k]

theorem necessary (h : Nat → H) (X Y : G) {j : H → G} (hom : Hom j)
    (inj : Injective j) (res : Residual G) (marks : ∀ i, j (h i) = W X Y i) :
    PeriodicSeparation h := by
  intro x y ne
  obtain ⟨q,diff⟩ := res (j x) (j y) (fun eq => ne (inj x y eq))
  refine ⟨q.pre hom,diff,?_⟩
  have eq : (fun i => (q.pre hom).fn (h i)) = W (q.fn X) (q.fn Y) := by
    funext i
    change q.fn (j (h i)) = _
    rw [marks,q.mult.output]
  rw [eq]
  exact finite_period q.covered _ _

/-! Passing to the subgroup generated by the two controls. -/

inductive Span (v : I → G) : G → Prop
  | unit : Span v 1
  | mark (i : I) : Span v (v i)
  | mul {x y} : Span v x → Span v y → Span v (x*y)
  | inverse {x} : Span v x → Span v (inv x)

def Generates (v : I → G) := ∀ x, Span v x

def pair (X Y : G) (b : Bool) := if b then X else Y

theorem Span.pow {v : I → G} {x : G} (mem : Span v x) (n : Nat) : Span v (power x n) := by
  induction n with
  | zero => exact .unit
  | succ n ih => exact .mul ih mem

theorem output_mem (X Y : G) (i : Nat) : Span (pair X Y) (W X Y i) := by
  have x : Span (pair X Y) X := .mark true
  have y : Span (pair X Y) Y := .mark false
  let n := 6*i+3
  exact (((x.pow n).mul (y.pow n)).mul (((x.mul y).pow n).inverse)).pow 2

theorem image_mem {j : H → G} (hom : Hom j) {h : Nat → H} (gen : Generates h)
    {X Y : G} (marks : ∀ i, j (h i) = W X Y i) (x : H) :
    Span (pair X Y) (j x) := by
  induction gen x with
  | unit => rw [hom.unit]; exact .unit
  | mark i => rw [marks]; exact output_mem _ _ _
  | mul _ _ a b => rw [hom]; exact .mul a b
  | inverse _ a => rw [hom.inverse]; exact .inverse a

def Subgroup (v : I → G) := {x : G // Span v x}

namespace Subgroup

variable {v : I → G}

def embed (x : Subgroup v) : G := x.val

theorem ext {x y : Subgroup v} (h : x.val = y.val) : x = y := Subtype.ext h

instance : Group (Subgroup v) where
  ofNat := ⟨1,.unit⟩
  mul x y := ⟨x.val*y.val, .mul x.property y.property⟩
  inv x := ⟨inv x.val, .inverse x.property⟩
  assoc x y z := ext (assoc x.val y.val z.val)
  left x := ext (left x.val)
  right x := ext (right x.val)
  linv x := ext (linv x.val)
  rinv x := ext (rinv x.val)

theorem inclusion (v : I → G) : Hom (embed (v := v)) := fun _ _ => rfl

def mark (v : I → G) (i : I) : Subgroup v := ⟨v i,.mark i⟩

theorem generated (v : I → G) : Generates (mark v) := by
  rintro ⟨x,hx⟩
  induction hx with
  | unit => exact .unit
  | mark i => exact .mark i
  | mul _ _ a b => exact .mul a b
  | inverse _ a => exact .inverse a

end Subgroup

theorem restrict {j : H → G} (hom : Hom j) (inj : Injective j) (res : Residual G) :
    Residual H := by
  intro x y ne
  obtain ⟨q,sep⟩ := res (j x) (j y) (fun eq => ne (inj _ _ eq))
  exact ⟨q.pre hom,sep⟩

/-- The host itself must be generated by the two controls. -/
def Realized (h : Nat → H) :=
  ∃ (G : Type) (_ : Group G) (X Y : G) (j : H → G),
    Residual G ∧ Generates (pair X Y) ∧ Hom j ∧ Injective j ∧
    ∀ i, j (h i) = W X Y i

theorem shrink {j : H → G} {h : Nat → H} (gen : Generates h)
    (hom : Hom j) (inj : Injective j) (res : Residual G)
    {X Y : G} (marks : ∀ i, j (h i) = W X Y i) : Realized h := by
  let v := pair X Y
  let key := Subgroup.mark v
  let lift := fun x => (⟨j x,image_mem hom gen marks x⟩ : Subgroup v)
  refine ⟨Subgroup v,inferInstance,key true,key false,lift,?_,?_,?_,?_,?_⟩
  · exact restrict (Subgroup.inclusion v) (fun _ _ eq => Subgroup.ext eq) res
  · have eq : pair (key true) (key false) = key := by funext b; cases b <;> rfl
    rw [eq]
    exact Subgroup.generated v
  · exact fun x y => Subgroup.ext (hom x y)
  · exact fun x y eq => inj x y (congrArg Subgroup.embed eq)
  intro i
  apply Subgroup.ext
  exact (marks i).trans ((Subgroup.inclusion v).output (key true) (key false) i).symm

/-! Each separating map will supply a finite control group. The
    resulting coordinates may have different sizes and periods. -/

def rightTranslation (g : G) : Motion G where
  run x := x*g
  back x := x*inv g
  undo x := by simp only [assoc,rinv,right]
  redo x := by simp only [assoc,linv,right]

theorem translation_mul : Hom (rightTranslation (G := G)) := by
  intro x y
  apply TapeAction.ext
  intro z
  exact (assoc z x y).symm

theorem translation_injective : Injective (rightTranslation (G := G)) := by
  intro x y eq
  have h := congrArg (fun m : Motion G => m.run 1) eq
  simpa only [rightTranslation,left] using h

/-- One finite target used to witness periodic separation. -/
structure Device (h : Nat → H) where
  q : Projection H
  X : q.Q
  Y : q.Q
  read : ∀ i, q.fn (h i) = W X Y i

def Product (q : I → Projection H) := (i : I) → (q i).Q

namespace Product
variable (q : I → Projection H)

instance : Group (Product q) where
  ofNat := fun _ => 1
  mul x y := fun i => x i * y i
  inv x := fun i => inv (x i)
  assoc x y z := funext (fun i => assoc (x i) (y i) (z i))
  left x := funext (fun i => left (x i))
  right x := funext (fun i => right (x i))
  linv x := funext (fun i => linv (x i))
  rinv x := funext (fun i => rinv (x i))

def coordinate (i : I) : Projection (Product q) where
  Q := (q i).Q
  covered := (q i).covered
  fn x := x i
  mult := fun _ _ => rfl

theorem residual : Residual (Product q) := by
  intro x y ne
  apply Classical.byContradiction
  intro no
  apply ne
  apply funext
  intro i
  exact Classical.byContradiction (fun diff => no ⟨coordinate q i,diff⟩)

def diagonal (x : H) : Product q := fun i => (q i).fn x

theorem diagonal_mul : Hom (diagonal q) := fun x y =>
  funext (fun i => (q i).mult x y)

theorem diagonal_inj (sep : ∀ x y, x ≠ y → ∃ i, (q i).fn x ≠ (q i).fn y) :
    Injective (diagonal q) := by
  intro x y eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,diff⟩ := sep x y ne
  exact diff (congrFun eq i)

end Product

abbrev Different (H : Type) := {p : H × H // p.1 ≠ p.2}

theorem assemble {h : Nat → H} (gen : Generates h) (D : Different H → Device h)
    (sep : ∀ i, (D i).q.fn i.val.1 ≠ (D i).q.fn i.val.2) : Realized h := by
  let q := fun i => (D i).q
  let X : Product q := fun i => (D i).X
  let Y : Product q := fun i => (D i).Y
  have inj : Injective (Product.diagonal q) :=
    Product.diagonal_inj q (fun x y ne => ⟨⟨(x,y),ne⟩,sep ⟨(x,y),ne⟩⟩)
  apply shrink gen (Product.diagonal_mul q) inj (Product.residual q) (X := X) (Y := Y)
  intro t
  apply funext
  intro i
  exact ((D i).read t).trans ((Product.coordinate q i).mult.output X Y t).symm

def placed (q : Projection H) (m : Nat) : Projection H where
  Q := Control m q.Q
  covered := covered_control m q.covered
  fn x := place (home m) (rightTranslation (q.fn x))
  mult := by
    intro a b
    dsimp only
    rw [q.mult,translation_mul,place_mul]

theorem placed_eq (q : Projection H) (m : Nat) (x y : H) :
    (placed q m).fn x = (placed q m).fn y ↔ q.fn x = q.fn y := by
  change place (home m) (rightTranslation (q.fn x)) = place _ (rightTranslation (q.fn y)) ↔ _
  rw [place_eq]
  exact ⟨translation_injective _ _,congrArg _⟩

/-- Apply the periodic tape once to the full first period of the
    projected list. Its home action reflects equality of every pair. -/
theorem finite_device {h : Nat → H} (q : Projection H)
    (rep : Repeats (fun i => q.fn (h i))) :
    ∃ D : Device h, ∀ x y, D.q.fn x = D.q.fn y ↔ q.fn x = q.fn y := by
  obtain ⟨n,pos,repeats⟩ := rep
  let p := fun i : Fin n => rightTranslation (q.fn (h i.val))
  obtain ⟨X,Y,read⟩ := TapeReadout.cyclic pos p
  refine ⟨⟨placed q (6*n-1),X,Y,?_⟩,placed_eq _ _⟩
  intro i
  change place _ (rightTranslation (q.fn (h i))) = query X Y (6*i+3)
  rw [read]
  exact congrArg (fun a => place (home (6*n-1)) (rightTranslation a)) (repeats i)

theorem sufficient {h : Nat → H} (gen : Generates h) (sep : PeriodicSeparation h) :
    Realized h := by
  have pick (i : Different H) : ∃ D : Device h, D.q.fn i.val.1 ≠ D.q.fn i.val.2 := by
    obtain ⟨q,diff,rep⟩ := sep _ _ i.property
    obtain ⟨D,equiv⟩ := finite_device q rep
    exact ⟨D,fun eq => diff ((equiv _ _).mp eq)⟩
  obtain ⟨D,separate⟩ := Classical.skolem.mp pick
  exact assemble gen D separate

/-- Exact marked criterion. The separating family can use a different
    finite target and a different positive period for every unequal pair. -/
theorem marked_iff {h : Nat → H} (gen : Generates h) :
    Realized h ↔ PeriodicSeparation h := by
  constructor
  · rintro ⟨G,grp,X,Y,j,res,_,hom,inj,marks⟩
    exact necessary h X Y hom inj res marks
  exact sufficient gen

end TapeRange
