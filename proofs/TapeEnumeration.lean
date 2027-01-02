/-!
Enumerating exact readouts for research/words/power_range.md. Prepend TapeRange
and its dependencies. The argument allows repeated representatives of a
finite quotient, but forbids repeated *group elements* in the infinite case.
-/
namespace TapeEnumeration

open ThreePass ThreePass.Group TapeRange

variable {H G : Type} [Group H] [Group G]

def Onto {A B : Type} (f : A → B) := ∀ y, ∃ x, f x = y

def Counted (H : Type) := ∃ e : Nat → H, Onto e

def Refines (p q : Projection H) :=
  ∀ x y, q.fn x = q.fn y → p.fn x = p.fn y

local instance : Group (H × G) where
  ofNat := (1,1)
  mul x y := (x.1*y.1,x.2*y.2)
  inv x := (inv x.1,inv x.2)
  assoc x y z := Prod.ext (assoc x.1 y.1 z.1) (assoc x.2 y.2 z.2)
  left x := Prod.ext (left x.1) (left x.2)
  right x := Prod.ext (right x.1) (right x.2)
  linv x := Prod.ext (linv x.1) (linv x.2)
  rinv x := Prod.ext (rinv x.1) (rinv x.2)

def base (H : Type) [Group H] : Projection H where
  Q := TapeAction.Motion Bool
  covered := covered_motion covered_bool
  fn _ := 1
  mult := fun _ _ => (left _).symm

def join (p q : Projection H) : Projection H where
  Q := p.Q × q.Q
  covered := p.covered.prod q.covered
  fn x := (p.fn x,q.fn x)
  mult := fun x y => Prod.ext (p.mult x y) (q.mult x y)

theorem distinguish (res : Residual H) (pairs : List (H × H)) :
    ∃ p : Projection H, ∀ z ∈ pairs, z.1 ≠ z.2 → p.fn z.1 ≠ p.fn z.2 := by
  induction pairs with
  | nil => exact ⟨base H,by simp⟩
  | cons z zs ih =>
    obtain ⟨p,hp⟩ := ih
    by_cases eq : z.1 = z.2
    · refine ⟨p,fun y mem ne => hp y ?_ ne⟩
      exact (List.mem_cons.mp mem).resolve_left (fun e => ne (e.symm ▸ eq))
    obtain ⟨q,hq⟩ := res _ _ eq
    refine ⟨join p q,?_⟩
    intro y mem ne same
    rcases List.mem_cons.mp mem with rfl | rest
    · exact hq (congrArg Prod.snd same)
    exact hp y rest ne (congrArg Prod.fst same)

structure Tower (H : Type) [Group H] where
  q : Nat → Projection H
  start : ∀ x y, (q 0).fn x = (q 0).fn y
  step : ∀ i, Refines (q i) (q (i+1))
  sep : ∀ x y, x ≠ y → ∃ i, (q i).fn x ≠ (q i).fn y

theorem tower (res : Residual H) {e : Nat → H} (full : Onto e) :
    Nonempty (Tower H) := by
  let pairs := fun n => (List.range n).bind fun i => (List.range n).map fun j => (e i,e j)
  obtain ⟨r,hr⟩ := Classical.skolem.mp (fun n => distinguish res (pairs n))
  let q := fun n => Nat.rec (motive := fun _ => Projection H) (base H)
    (fun i p => join p (r i)) n
  refine ⟨q,fun _ _ => rfl,fun _ _ _ eq => congrArg Prod.fst eq,?_⟩
  intro x y ne
  obtain ⟨i,rfl⟩ := full x
  obtain ⟨j,rfl⟩ := full y
  let n := i+j+1
  have hi : i < n := by change i < i+j+1; omega
  have hj : j < n := by change j < i+j+1; omega
  have mem : (e i,e j) ∈ pairs n := List.mem_bind.mpr ⟨i,List.mem_range.mpr hi,
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  exact ⟨n+1,fun eq => hr n _ mem ne (congrArg Prod.snd eq)⟩

theorem representatives (q : Projection H) :
    ∃ rs : List H, ∀ x, ∃ r ∈ rs, q.fn r = q.fn x := by
  have pick (y : q.Q) : ∃ r, ∀ x, q.fn x = y → q.fn r = y := by
    by_cases has : ∃ r, q.fn r = y
    · obtain ⟨r,h⟩ := has
      exact ⟨r,fun _ _ => h⟩
    exact ⟨1,fun x eq => (has ⟨x,eq⟩).elim⟩
  obtain ⟨rep,hit⟩ := Classical.skolem.mp pick
  obtain ⟨ys,all⟩ := q.covered
  exact ⟨ys.map rep,fun x => ⟨rep (q.fn x),List.mem_map.mpr ⟨_,all _,rfl⟩,hit _ x rfl⟩⟩

/-- A finite-index fiber in an infinite group cannot be exhausted by any list. -/
theorem fresh (inf : ¬ Covered H) (q : Projection H) (x : H) (used : List H) :
    ∃ y, q.fn y = q.fn x ∧ y ∉ used := by
  apply Classical.byContradiction
  intro no
  obtain ⟨rs,reps⟩ := representatives q
  apply inf
  refine ⟨rs.bind (fun r => used.map fun z => r*(inv x*z)),?_⟩
  intro y
  obtain ⟨r,mem,eq⟩ := reps y
  have hit : x*(inv r*y) ∈ used := by
    apply Classical.byContradiction
    exact fun miss => no ⟨_,by rw [q.mult,q.mult,q.mult.inverse,eq,linv,right],miss⟩
  refine List.mem_bind.mpr ⟨r,mem,List.mem_map.mpr ⟨_,hit,?_⟩⟩
  simp only [← assoc,rinv,linv,left,right,assoc r (inv x) x]

/-! An increasing family of injective prefixes. -/

structure Block (H : Type) where
  len : Nat
  val : Nat → H
  pos : 0 < len
  distinct : ∀ i j, i < len → j < len → val i = val j → i = j

namespace Block

variable {p q : Projection H} {a b c : Block H}

def Has (a : Block H) (x : H) := ∃ i, i < a.len ∧ a.val i = x

def Covers (a : Block H) (q : Projection H) :=
  ∀ x, ∃ i, i < a.len ∧ q.fn (a.val i) = q.fn x

variable {r : Nat}

def Scaled (r : Nat) (a : Block H) := ∃ n : Nat, a.len = (r+2)^n

structure Extends (r : Nat) (q : Projection H) (a b : Block H) : Prop where
  multiple : a.len ∣ b.len
  le : a.len ≤ b.len
  scaled : Scaled r a → Scaled r b
  keep : ∀ i, i < a.len → b.val i = a.val i
  repeatAt : ∀ i, i < b.len → q.fn (b.val i) = q.fn (a.val (i%a.len))

theorem Extends.refl (q : Projection H) (a : Block H) : Extends r q a a :=
  ⟨Nat.dvd_refl _,Nat.le_refl _,fun h => h,fun _ _ => rfl,
    fun _ hi => by rw [Nat.mod_eq_of_lt hi]⟩

theorem Extends.trans (ab : Extends r p a b) (bc : Extends r q b c) (pq : Refines p q) :
    Extends r p a c := by
  refine ⟨Nat.dvd_trans ab.multiple bc.multiple,Nat.le_trans ab.le bc.le,
    fun h => bc.scaled (ab.scaled h),?_,?_⟩
  · intro i hi
    exact (bc.keep i (Nat.lt_of_lt_of_le hi ab.le)).trans (ab.keep i hi)
  intro i hi
  refine (pq _ _ (bc.repeatAt i hi)).trans ?_
  rw [ab.repeatAt _ (Nat.mod_lt i b.pos),Nat.mod_mod_of_dvd _ ab.multiple]

theorem Extends.has (ab : Extends r p a b) {x : H} (ax : Has a x) : Has b x := by
  obtain ⟨i,hi,eq⟩ := ax
  exact ⟨i,Nat.lt_of_lt_of_le hi ab.le,(ab.keep i hi).trans eq⟩

theorem Extends.covers (ab : Extends r p a b) (cov : Covers a q) : Covers b q := by
  intro x
  obtain ⟨i,hi,eq⟩ := cov x
  exact ⟨i,Nat.lt_of_lt_of_le hi ab.le,by rw [ab.keep i hi,eq]⟩

theorem nextValue (inf : ¬ Covered H) (q : Projection H) (b : Block H) (x y : H) :
    ∃ z, q.fn z = q.fn y ∧ z ≠ x ∧ ¬ Has b z := by
  obtain ⟨z,eq,miss⟩ := fresh inf q y (x :: (List.range b.len).map b.val)
  refine ⟨z,eq,fun e => miss (List.mem_cons.mpr (.inl e)),?_⟩
  rintro ⟨i,hi,hit⟩
  exact miss (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,hit⟩)))

def snoc (b : Block H) (z : H) (miss : ¬ Has b z) : Block H where
  len := b.len + 1
  val i := if i = b.len then z else b.val i
  pos := Nat.succ_pos _
  distinct := by
    intro i j hi hj eq
    dsimp only at eq
    split at eq <;> split at eq
    · omega
    · exact (miss ⟨j,by omega,eq.symm⟩).elim
    · exact (miss ⟨i,by omega,eq⟩).elim
    exact b.distinct i j (by omega) (by omega) eq

/-- Extend to an arbitrary length, repeating the prescribed projection
    and reserving the specified unseen element for insertion. -/
theorem pad (inf : ¬ Covered H) (q : Projection H) (a : Block H) {x : H}
    (unused : ¬ Has a x) (d : Nat) :
    ∃ b : Block H, b.len = a.len + d ∧ ¬ Has b x ∧
      (∀ i, i < a.len → b.val i = a.val i) ∧
      ∀ i, i < b.len → q.fn (b.val i) = q.fn (a.val (i%a.len)) := by
  induction d with
  | zero =>
    exact ⟨a,rfl,unused,fun _ _ => rfl,fun _ hi => by rw [Nat.mod_eq_of_lt hi]⟩
  | succ d ih =>
    obtain ⟨b,sz,ux,keep,rep⟩ := ih
    obtain ⟨z,matchZ,ne,miss⟩ := nextValue inf q b x (a.val (b.len%a.len))
    refine ⟨snoc b z miss,congrArg Nat.succ sz,?_,?_,?_⟩
    · rintro ⟨i,hi,eq⟩
      change i < b.len + 1 at hi
      simp only [snoc] at eq
      split at eq
      · exact ne eq
      exact ux ⟨i,by omega,eq⟩
    · intro i hi
      simp only [snoc,if_neg (show i ≠ b.len by omega),keep i hi]
    intro i hi
    change i < b.len + 1 at hi
    by_cases eq : i = b.len
    · subst i
      simpa only [snoc,if_true] using matchZ
    simpa only [snoc,if_neg eq] using rep i (by omega)

def swapIn (b : Block H) (j : Nat) (x : H) (miss : ¬ Has b x) : Block H where
  len := b.len
  val i := if i = j then x else b.val i
  pos := b.pos
  distinct := by
    intro i k hi hk eq
    dsimp only at eq
    split at eq <;> split at eq
    · omega
    · exact (miss ⟨k,hk,eq.symm⟩).elim
    · exact (miss ⟨i,hi,eq⟩).elim
    exact b.distinct i k hi hk eq

/-- Multiply the length by r+2. Place a reserved element in the second copy at
    a position congruent to a matching representative in the first. -/
theorem insertNew (r : Nat) (inf : ¬ Covered H) (cov : Covers a q) {x : H} (ux : ¬ Has a x) :
    ∃ b : Block H, Extends r q a b ∧ a.len < b.len ∧ Has b x := by
  obtain ⟨i,hi,matchX⟩ := cov x
  obtain ⟨b,sz,miss,keep,rep⟩ := pad inf q a ux (a.len*(r+1))
  have size : b.len = a.len*(r+2) := by rw [sz,Nat.mul_succ a.len (r+1),Nat.add_comm]
  have big : a.len+a.len ≤ b.len := by
    rw [size,← Nat.mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  let j := a.len+i
  refine ⟨swapIn b j x miss,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · change a.len ∣ b.len
    exact ⟨_,size⟩
  · change a.len ≤ b.len
    omega
  · rintro ⟨n,hn⟩
    exact ⟨n+1,show b.len = (r+2)^(n+1) by rw [size,hn,Nat.pow_succ]⟩
  · intro k hk
    simp only [swapIn,if_neg (show k ≠ j by omega),keep k hk]
  · intro k hk
    by_cases eq : k = j
    · subst k
      simp only [swapIn,if_true,j,Nat.add_mod_left,Nat.mod_eq_of_lt hi,matchX]
    simpa only [swapIn,if_neg eq] using rep k hk
  · change a.len < b.len
    omega
  exact ⟨j,show j < b.len by omega,by simp [swapIn]⟩

theorem requests (r : Nat) (inf : ¬ Covered H) (cov : Covers a q) (xs : List H) :
    ∃ b : Block H, Extends r q a b ∧ ∀ x ∈ xs, Has b x := by
  induction xs with
  | nil => exact ⟨a,Extends.refl q a,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,ab,hit⟩ := ih
    by_cases seen : Has b x
    · exact ⟨b,ab,by simpa only [List.forall_mem_cons] using And.intro seen hit⟩
    obtain ⟨c,bc,_,hx⟩ := insertNew r inf (ab.covers cov) seen
    refine ⟨c,ab.trans bc (fun _ _ e => e),?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact hx
    exact bc.has (hit y tail)

theorem refineBlock (r : Nat) (inf : ¬ Covered H) (cov : Covers a p) (q : Projection H) (x : H) :
    ∃ b : Block H, Extends r p a b ∧ a.len < b.len ∧ Has b x ∧ Covers b q := by
  obtain ⟨_,_,_,freshOne⟩ := nextValue inf p a x x
  obtain ⟨b,ab,grow,_⟩ := insertNew r inf cov freshOne
  obtain ⟨rs,reps⟩ := representatives q
  obtain ⟨c,bc,hit⟩ := requests r inf (ab.covers cov) (x :: rs)
  refine ⟨c,ab.trans bc (fun _ _ e => e),Nat.lt_of_lt_of_le grow bc.le,
    hit x (List.mem_cons_self _ _),?_⟩
  intro y
  obtain ⟨r,mem,eq⟩ := reps y
  obtain ⟨i,hi,hr⟩ := hit r (List.mem_cons.mpr (.inr mem))
  exact ⟨i,hi,by rw [hr,eq]⟩

end Block

open Block

namespace Tower

variable (T : Tower H)

theorem refines {i j : Nat} (le : i ≤ j) : Refines (T.q i) (T.q j) := by
  induction le with
  | refl => exact fun _ _ e => e
  | @step k _ ih => exact fun x y e => ih x y (T.step k x y e)

def first (H : Type) [Group H] : Block H :=
  ⟨1,fun _ => 1,by decide,by intro i j hi hj _; omega⟩

def Stage (i : Nat) := {a : Block H // a.Covers (T.q i)}

def startBlock : T.Stage 0 :=
  ⟨first H,fun _ => ⟨0,Nat.succ_pos _,T.start _ _⟩⟩

variable (r : Nat) (inf : ¬ Covered H) (e : Nat → H)

theorem advance (inf : ¬ Covered H) (e : Nat → H) (i : Nat) (a : T.Stage i) :
    ∃ b : T.Stage (i+1), Extends r (T.q i) a.val b.val ∧
      a.val.len < b.val.len ∧ b.val.Has (e i) := by
  obtain ⟨b,ext,grow,hit,cov⟩ := refineBlock r inf a.property (T.q (i+1)) (e i)
  exact ⟨⟨b,cov⟩,ext,grow,hit⟩

noncomputable def stages (inf : ¬ Covered H) (e : Nat → H) : ∀ i, T.Stage i
  | 0 => T.startBlock
  | i+1 => Classical.choose (T.advance r inf e i (stages inf e i))

noncomputable def block (inf : ¬ Covered H) (e : Nat → H) (i : Nat) :=
  (T.stages r inf e i).val

theorem consecutive (i : Nat) :
    Extends r (T.q i) (T.block r inf e i) (T.block r inf e (i+1)) ∧
      (T.block r inf e i).len < (T.block r inf e (i+1)).len ∧
      (T.block r inf e (i+1)).Has (e i) := by
  unfold block
  simp only [stages]
  exact Classical.choose_spec (T.advance r inf e i (T.stages r inf e i))

theorem consistent {i j : Nat} (le : i ≤ j) :
    Extends r (T.q i) (T.block r inf e i) (T.block r inf e j) := by
  induction le with
  | refl => exact Extends.refl _ _
  | @step k ik ih =>
    exact ih.trans (T.consecutive r inf e k).1 (T.refines ik)

theorem length (i : Nat) : i < (T.block r inf e i).len := by
  induction i with
  | zero => exact (T.block r inf e 0).pos
  | succ i ih => exact Nat.lt_of_le_of_lt ih (T.consecutive r inf e i).2.1

theorem scaled (i : Nat) : Scaled r (T.block r inf e i) := by
  apply (T.consistent r inf e (Nat.zero_le i)).scaled
  exact ⟨0,rfl⟩

noncomputable def listing (inf : ¬ Covered H) (e : Nat → H) (i : Nat) :=
  (T.block r inf e i).val i

theorem agrees {i j : Nat} (lt : i < (T.block r inf e j).len) :
    T.listing r inf e i = (T.block r inf e j).val i := by
  have hi := T.consistent r inf e (Nat.le_add_right i j)
  have hj := T.consistent r inf e (Nat.le_add_left j i)
  exact (hi.keep i (T.length r inf e i)).symm.trans (hj.keep i lt)

theorem injective : Injective (T.listing r inf e) := by
  intro i j eq
  have big := T.length r inf e (i+j)
  have hi : i < (T.block r inf e (i+j)).len := by omega
  have hj : j < (T.block r inf e (i+j)).len := by omega
  apply (T.block r inf e (i+j)).distinct i j hi hj
  exact (T.agrees r inf e hi).symm.trans (eq.trans (T.agrees r inf e hj))

theorem onto (full : Onto e) : Onto (T.listing r inf e) := by
  intro x
  obtain ⟨i,rfl⟩ := full x
  obtain ⟨j,hj,eq⟩ := (T.consecutive r inf e i).2.2
  exact ⟨j,(T.agrees r inf e hj).trans eq⟩

theorem periodic (j : Nat) :
    ∃ n : Nat, ∀ i, (T.q j).fn (T.listing r inf e i) =
      (T.q j).fn (T.listing r inf e (i%((r+2)^n))) := by
  obtain ⟨n,size⟩ := T.scaled r inf e j
  refine ⟨n,?_⟩
  intro i
  have big := T.length r inf e (i+j)
  have hi : i < (T.block r inf e (i+j)).len := by omega
  have hj := T.consistent r inf e (Nat.le_add_left j i)
  rw [← size,T.agrees r inf e hi,hj.repeatAt i hi,T.agrees r inf e
    (Nat.mod_lt i (T.block r inf e j).pos)]

end Tower

def PowerSeparation (d : Nat) (h : Nat → H) :=
  ∀ x y : H, x ≠ y → ∃ q : Projection H, q.fn x ≠ q.fn y ∧
    ∃ n : Nat, ∀ i, q.fn (h i) = q.fn (h (i%(d^n)))

theorem PowerSeparation.periodic {d : Nat} (pos : 0 < d) {h : Nat → H} (sep : PowerSeparation d h) :
    PeriodicSeparation h := by
  intro x y ne
  obtain ⟨q,diff,n,rep⟩ := sep x y ne
  exact ⟨q,diff,d^n,Nat.pow_pos pos,rep⟩

/-- The radix d can be any integer at least two, independently of
    the orders of the separating quotients. -/
theorem infinite_listing {d : Nat} (radix : 2 ≤ d)
    (inf : ¬ Covered H) (cn : Counted H) (res : Residual H) :
    ∃ h : Nat → H, Onto h ∧ Injective h ∧ PowerSeparation d h := by
  obtain ⟨r,rfl⟩ : ∃ r, d = r+2 := ⟨d-2,by omega⟩
  obtain ⟨e,full⟩ := cn
  obtain ⟨T⟩ := tower res full
  refine ⟨T.listing r inf e,T.onto r inf e full,T.injective r inf e,?_⟩
  intro x y ne
  obtain ⟨j,diff⟩ := T.sep x y ne
  exact ⟨T.q j,diff,T.periodic r inf e j⟩

theorem finite_listing (fin : Covered H) :
    ∃ h : Nat → H, Onto h ∧ PeriodicSeparation h := by
  obtain ⟨xs,all⟩ := fin
  let h := fun i : Nat => xs.getD (i%xs.length) 1
  refine ⟨h,?_,?_⟩
  · intro x
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (all x)
    refine ⟨i,?_⟩
    simp only [h,Nat.mod_eq_of_lt hi,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi,Option.getD_some,eq]
  intro x y ne
  let q : Projection H := ⟨H,⟨xs,all⟩,id,fun _ _ => rfl⟩
  refine ⟨q,ne,xs.length,List.length_pos_of_mem (all x),?_⟩
  intro i
  simp only [h,Nat.mod_mod]

theorem generates {h : Nat → H} (full : Onto h) : Generates h := by
  intro x
  obtain ⟨i,rfl⟩ := full x
  exact .mark i

/-- Range equality as sets with the inherited group operation.
    Each output lies in the embedding, and every embedded element occurs. -/
def Exact (H : Type) [Group H] :=
  ∃ (G : Type) (_ : Group G) (X Y : G) (j : H → G),
    Residual G ∧ Generates (pair X Y) ∧ Hom j ∧ Injective j ∧
    ∀ g, (∃ x, j x = g) ↔ ∃ i, W X Y i = g

theorem exact_iff_listing : Exact H ↔ ∃ h : Nat → H, Onto h ∧ Realized h := by
  constructor
  · rintro ⟨G,grp,X,Y,j,res,gen,hom,inj,same⟩
    obtain ⟨h,marks⟩ := Classical.skolem.mp
      (fun i => (same (W X Y i)).mpr ⟨i,rfl⟩)
    refine ⟨h,?_,G,grp,X,Y,j,res,gen,hom,inj,marks⟩
    intro x
    obtain ⟨i,eq⟩ := (same (j x)).mp ⟨x,rfl⟩
    exact ⟨i,inj _ _ ((marks i).trans eq)⟩
  rintro ⟨h,onto,G,grp,X,Y,j,res,gen,hom,inj,marks⟩
  refine ⟨G,grp,X,Y,j,res,gen,hom,inj,?_⟩
  intro g
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,rfl⟩ := onto x
    exact ⟨i,(marks i).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨h i,marks i⟩

theorem exact_once {d : Nat} (radix : 2 ≤ d)
    (inf : ¬ Covered H) (cn : Counted H) (res : Residual H) :
    ∃ h : Nat → H, Onto h ∧ Injective h ∧ PowerSeparation d h ∧ Realized h := by
  obtain ⟨h,onto,inj,sep⟩ := infinite_listing radix inf cn res
  exact ⟨h,onto,inj,sep,sufficient (generates onto) (sep.periodic (by omega))⟩

/-- The full discrete range theorem, including the finite case. -/
theorem range_iff : Exact H ↔ Counted H ∧ Residual H := by
  rw [exact_iff_listing]
  constructor
  · rintro ⟨h,onto,G,grp,X,Y,j,res,_,hom,inj,_⟩
    exact ⟨⟨h,onto⟩,restrict hom inj res⟩
  rintro ⟨cn,res⟩
  by_cases fin : Covered H
  · obtain ⟨h,onto,sep⟩ := finite_listing fin
    exact ⟨h,onto,sufficient (generates onto) sep⟩
  obtain ⟨h,onto,_,_,works⟩ := exact_once (Nat.le_refl 2) fin cn res
  exact ⟨h,onto,works⟩

end TapeEnumeration
