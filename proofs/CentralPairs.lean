/-!
Central probes for research/words/run_universal.md.
Prepend GraphReadout.lean and ShiftReadout.lean in that order.

The construction uses additive groups of exponent two. The two marker
coordinates interact through a bilinear map into the output space Q.
The third coordinate remains central even after adjoining all shifts.
The concrete construction below realizes any prescribed labels in Q.
Transport to a larger group assumes a center-preserving embedding.
Computable enumerability, existence of a finitely presented host and
physical realization are separate questions.
-/
namespace CentralPairs

open ShiftReadout

class Binary (A : Type) extends Add A, OfNat A 0 where
  assoc : ∀ a b c : A, a+b+c = a+(b+c)
  comm : ∀ a b : A, a+b = b+a
  zero : ∀ a : A, a+0 = a
  twice : ∀ a : A, a+a = 0

variable {F X U Q : Type} [Binary U] [Binary Q]
open Binary

local instance {A : Type} [Binary A] : Std.Associative (α := A) (· + ·) := ⟨assoc⟩
local instance {A : Type} [Binary A] : Std.Commutative (α := A) (· + ·) := ⟨comm⟩

theorem zero_left (x : U) : 0+x = x := by rw [comm,zero]

theorem map_zero (f : U → Q) (add : ∀ x y, f (x+y) = f x + f y) : f 0 = 0 := by
  have h := add 0 0
  rwa [twice,twice] at h

structure Form (U Q : Type) [Binary U] [Binary Q] where
  pair : U → U → Q
  add_left : ∀ x y z, pair (x+y) z = pair x z + pair y z
  add_right : ∀ x y z, pair x (y+z) = pair x y + pair x z

abbrev Core (U Q : Type) := U × U × Q

namespace Form
variable (B : Form U Q)

theorem zero_left_pair (u : U) : B.pair 0 u = 0 :=
  map_zero (fun x => B.pair x u) (fun x y => B.add_left x y u)

theorem zero_right_pair (u : U) : B.pair u 0 = 0 :=
  map_zero (B.pair u) (B.add_right u)

/-- The only cross term is from the first coordinate on the left
    to the second on the right. The inverse adds the diagonal term. -/
def base : Group (Core U Q) where
  e := (0,0,0)
  mul u v := (u.1+v.1,u.2.1+v.2.1,u.2.2+v.2.2+B.pair u.1 v.2.1)
  inv u := (u.1,u.2.1,u.2.2+B.pair u.1 u.2.1)
  assoc := by
    intro u v w
    simp only [assoc,B.add_left,B.add_right,Prod.mk.injEq,true_and]
    ac_rfl
  left := by intro u; simp only [zero_left,B.zero_left_pair,zero]
  right := by intro u; simp only [zero,B.zero_right_pair]
  linv := by
    intro u
    simp only [twice,Prod.mk.injEq,true_and]
    rw [comm u.2.2,assoc _ u.2.2 u.2.2,twice,zero,twice]
  rinv := by intro u; simp only [twice,← assoc,zero_left]

def first (x : U) : Core U Q := (x,0,0)
def second (y : U) : Core U Q := (0,y,0)

theorem cross (x y : U) :
    let a := B.base.mul (first x) (second y)
    B.base.mul a a = (0,0,B.pair x y) := by
  simp only [base,first,second,zero,zero_left,twice]

end Form

/-- Simultaneous right translation of the two coordinates leaves the
    pairing invariant. The marked vectors form an equivariant family. -/
structure System (G : Group F) (U Q : Type) [Binary U] [Binary Q] where
  form : Form U Q
  d : F → U
  shift : F → U → U
  add : ∀ a x y, shift a (x+y) = shift a x + shift a y
  idle : ∀ x, shift G.e x = x
  step : ∀ a b x, shift b (shift a x) = shift (G.mul a b) x
  invariant : ∀ a x y, form.pair (shift a x) (shift a y) = form.pair x y
  move : ∀ a f, shift a (d f) = d (G.mul f a)

variable {G : Group F}
abbrev State (F U Q : Type) := F × Core U Q

namespace System
variable (T : System G U Q)
open Form

theorem shift_zero (a : F) : T.shift a 0 = 0 := map_zero _ (T.add a)

def action : Action G T.form.base where
  shift a x := (T.shift a x.1,T.shift a x.2.1,x.2.2)
  unit := by intro a; simp only [base,T.shift_zero]
  product := by intro a x y; simp only [base,T.add,T.invariant]
  idle := by intro x; simp only [T.idle]
  step := by intro a b x; simp only [T.step]

def group := T.action.semi

def name (a : F) := T.form.pair (T.d a) (T.d G.e)

theorem difference (a b : F) :
    T.form.pair (T.d a) (T.d b) = T.name (G.mul a (G.inv b)) := by
  rw [← T.invariant (G.inv b),T.move,T.move,G.rinv]
  rfl

def center (c : Q) := T.action.lamp (0,0,c)

theorem central (c : Q) (x : State F U Q) :
    T.group.mul (T.center c) x = T.group.mul x (T.center c) := by
  simp only [group,Action.semi,center,Action.lamp,action,base,G.left,G.right,
    T.shift_zero,T.idle,zero,zero_left,T.form.zero_left_pair,T.form.zero_right_pair]
  rw [comm]

theorem center_eq (a b : Q) : T.center a = T.center b ↔ a = b :=
  ⟨fun h => congrArg (fun x : State F U Q => x.2.2.2) h,congrArg T.center⟩

theorem center_add (a b : Q) :
    T.group.mul (T.center a) (T.center b) = T.center (a+b) := by
  rw [group,center,center,center,Action.lamp_mul]
  simp only [base,zero,T.form.zero_left_pair]

theorem center_zero : T.center 0 = T.group.e := rfl

theorem center_inv (a : Q) : T.group.inv (T.center a) = T.center a :=
  inv_only T.group _ _ (by rw [T.center_add,twice,T.center_zero])

def M (a : F) := T.action.lamp (first (T.d a))
def H (a : F) := T.action.lamp (second (T.d a))

theorem m_two (a : F) : T.group.mul (T.M a) (T.M a) = T.group.e := by
  rw [group,M,Action.lamp_mul]
  simp only [first,base,twice,T.form.zero_right_pair,zero]
  rfl

theorem h_two (a : F) : T.group.mul (T.H a) (T.H a) = T.group.e := by
  rw [group,H,Action.lamp_mul]
  simp only [second,base,twice,T.form.zero_left_pair,zero]
  rfl

theorem markers (a : F) (nonzero : T.d a ≠ 0) : T.M a ≠ T.group.e ∧ T.H a ≠ T.group.e :=
  ⟨fun eq => nonzero (congrArg (fun x : State F U Q => x.2.1) eq),
   fun eq => nonzero (congrArg (fun x : State F U Q => x.2.2.1) eq)⟩

def atKey (a : F) (x : State F U Q) :=
  T.group.mul (T.group.mul (T.group.inv (T.action.key a)) x) (T.action.key a)

theorem move_m (a : F) : T.atKey a (T.M G.e) = T.M a := by
  rw [atKey,group,M,M,Action.conjugate]
  simp only [action,first,T.move,T.shift_zero,G.left]

theorem move_h (a : F) : T.atKey a (T.H G.e) = T.H a := by
  rw [atKey,group,H,H,Action.conjugate]
  simp only [action,second,T.move,T.shift_zero,G.left]

def probe (a b : F) :=
  let x := T.atKey a (T.M G.e)
  let y := T.atKey b (T.H G.e)
  T.group.mul (T.group.mul (T.group.inv x) (T.group.inv y)) (T.group.mul x y)

theorem commutator (a b : F) : T.probe a b = T.center (T.name (G.mul a (G.inv b))) := by
  have left := inv_only T.group _ _ (T.m_two a)
  have right := inv_only T.group _ _ (T.h_two b)
  simp only [probe,T.move_m,T.move_h,left,right]
  rw [group,M,H,Action.lamp_mul,Action.lamp_mul]
  exact (congrArg T.action.lamp (T.form.cross (T.d a) (T.d b))).trans
    (congrArg T.center (T.difference a b))

def commands (v : X → F) :=
  T.action.controls v (first (T.d G.e)) (second (T.d G.e))

theorem compiled (v : X → F) (u : Signed X) :
    eval T.group (T.commands v) (query u) = T.center (T.name (eval G v u)) := by
  rw [commands,group,Action.compiled]
  have shift : T.action.shift (eval G v u) (first (T.d G.e)) = first (Q := Q) (T.d (eval G v u)) := by
    simp only [action,first,T.move,T.shift_zero,G.left]
  rw [shift]
  exact congrArg T.action.lamp (T.form.cross _ _)

theorem output_order (a : F) :
    let x := T.probe a G.e
    (x = T.group.e ↔ T.name a = 0) ∧ T.group.mul x x = T.group.e := by
  simp only [T.commutator,inv_e,G.right,T.center_add,twice]
  exact ⟨T.center_eq _ 0,rfl⟩

theorem output_central (a b : F) (x : State F U Q) :
    T.group.mul (T.probe a b) x = T.group.mul x (T.probe a b) := by
  rw [T.commutator,T.central]

end System

def total (v : X → Q) : List X → Q
  | [] => 0
  | a::as => v a + total v as

namespace System
variable (T : System G U Q)

/-- Signs disappear in any elementary abelian two-group. -/
theorem sum_eval (v : X → Q) (w : Signed X) :
    eval T.group (fun x => T.center (v x)) w = T.center (total v (w.map Prod.fst)) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨x,b⟩ := t
    simp only [eval,T.center_inv,ite_self,ih,T.center_add,List.map_cons,total]

/-- Both directions, including repetitions and arbitrary signs. -/
theorem all_relations (v : X → F) (u w : Signed (Signed X)) :
    let out := fun t => eval T.group (T.commands v) (query t)
    let z := fun t => T.name (eval G v t)
    eval T.group out u = eval T.group out w ↔
      total z (u.map Prod.fst) = total z (w.map Prod.fst) := by
  dsimp only
  simp only [T.compiled,T.sum_eval,T.center_eq]

end System

/-! Construct the binary vector space on F without a support bound.
    Two finite lists represent the same vector when every assignment
    into a binary space has the same sum. -/

theorem total_append (v : X → Q) (u w : List X) :
    total v (u ++ w) = total v u + total v w := by
  induction u with
  | nil => rw [List.nil_append,total,zero_left]
  | cons a u ih => rw [List.cons_append,total,ih,total,assoc]

def agreement (F : Type) : Setoid (List F) where
  r u w := ∀ (A : Type) [Binary A] (v : F → A), total v u = total v w
  iseqv := ⟨fun _ _ _ _ => rfl,fun eq A _ v => (eq A v).symm,
    fun ab bc A _ v => (ab A v).trans (bc A v)⟩

def Free (F : Type) := Quotient (agreement F)

namespace Free

def pack (w : List F) : Free F := Quotient.mk (agreement F) w

theorem induct {C : Free F → Prop} (x : Free F) (rep : ∀ w, C (pack w)) : C x :=
  Quotient.inductionOn (motive := C) x rep

def sum (x y : Free F) : Free F :=
  Quotient.liftOn₂ (s₁ := agreement F) (s₂ := agreement F) x y
    (fun u w => pack (u ++ w)) (by
      intro a b c d ac bd
      apply Quotient.sound (s := agreement F)
      intro A binary v
      rw [total_append,total_append,ac A v,bd A v])

def value (v : F → Q) (x : Free F) : Q :=
  Quotient.liftOn (s := agreement F) x (total v) (fun _ _ eq => eq Q v)

theorem ext {x y : Free F} (test : ∀ (A : Type) [Binary A] (v : F → A), value v x = value v y) :
    x = y := by
  induction x using induct with | rep u =>
  induction y using induct with | rep w =>
  exact Quotient.sound (s := agreement F) test

theorem value_sum (v : F → Q) (x y : Free F) :
    value v (sum x y) = value v x + value v y := by
  induction x using induct with | rep u =>
  induction y using induct with | rep w =>
  exact total_append v u w

instance : Binary (Free F) where
  add := sum
  ofNat := pack []
  assoc := by
    intro x y z
    apply ext
    intro A binary v
    change value v (sum (sum x y) z) = value v (sum x (sum y z))
    simp only [value_sum,assoc]
  comm := by
    intro x y
    apply ext
    intro A binary v
    change value v (sum x y) = value v (sum y x)
    rw [value_sum,value_sum,comm]
  zero := by
    intro x
    apply ext
    intro A binary v
    change value v (sum x (pack [])) = value v x
    rw [value_sum,show value v (pack []) = 0 from rfl,zero]
  twice := by
    intro x
    apply ext
    intro A binary v
    change value v (sum x x) = 0
    rw [value_sum,twice]

def basis (f : F) := pack [f]

theorem value_basis (v : F → Q) (f : F) : value v (basis f) = v f := zero _

theorem value_add (v : F → Q) (x y : Free F) :
    value v (x+y) = value v x + value v y := value_sum v x y

theorem value_linear (v w : F → Q) (x : Free F) :
    value (fun f => v f + w f) x = value v x + value w x := by
  induction x using induct with | rep u =>
  change total _ u = total v u + total w u
  induction u with
  | nil => exact (zero _).symm
  | cons i u ih => simp only [total,ih]; ac_rfl

theorem compose (b : F → U) (v : U → Q) (linear : ∀ x y, v (x+y) = v x + v y)
    (x : Free F) : v (value b x) = value (fun f => v (b f)) x := by
  induction x using induct with | rep u =>
  change v (total b u) = total _ u
  induction u with
  | nil => exact map_zero _ linear
  | cons i u ih => simp only [total,linear,ih]

theorem recover (x : Free F) : value basis x = x := by
  induction x using induct with | rep u =>
  change total basis u = pack u
  induction u with
  | nil => rfl
  | cons i u ih => rw [total,ih]; rfl

def shift (G : Group F) (a : F) (x : Free F) :=
  value (fun i => basis (G.mul i a)) x

theorem shift_value (G : Group F) (a : F) (v : F → Q) (x : Free F) :
    value v (shift G a x) = value (fun i => v (G.mul i a)) x := by
  unfold shift
  rw [compose _ _ (value_add v)]
  simp only [value_basis]

def form (G : Group F) (z : F → Q) : Form (Free F) Q where
  pair x y := value (fun i => value (fun j => z (G.mul i (G.inv j))) y) x
  add_left := by intro x y w; exact value_add _ _ _
  add_right := by intro x y w; simp only [value_add,value_linear]

theorem pair_basis (G : Group F) (z : F → Q) (i j : F) :
    (form G z).pair (basis i) (basis j) = z (G.mul i (G.inv j)) := by
  simp only [form,value_basis]

def system (G : Group F) (z : F → Q) : System G (Free F) Q where
  form := form G z
  d := basis
  shift := shift G
  add := fun _ => value_add _
  idle := by intro x; simp only [shift,G.right,recover]
  step := by
    intro a b x
    change value _ (shift G a x) = _
    rw [shift_value]
    simp only [shift,G.assoc]
  invariant := by
    intro a x y
    have cancel (i j : F) : G.mul (G.mul i a) (G.inv (G.mul j a)) = G.mul i (G.inv j) := by
      rw [inv_mul,← G.assoc,G.assoc i a,G.rinv,G.right]
    simp only [form,shift_value,cancel]
  move := by intro a f; exact value_basis _ _

local instance boolBinary : Binary Bool where
  add := xor
  ofNat := false
  assoc := Bool.xor_assoc
  comm := Bool.xor_comm
  zero := Bool.xor_false
  twice := Bool.xor_self

theorem nonzero (i : F) : basis i ≠ 0 := by
  intro eq
  have bad := congrArg (value (fun _ : F => true)) eq
  change true = false at bad
  contradiction

theorem spans (x : Free F) : ∃ w, total basis w = x := by
  induction x using induct with | rep u =>
  exact ⟨u,recover (pack u)⟩

variable (G : Group F) (z : F → Q)

theorem labels (i : F) : (system G z).name i = z i := by
  change (form G z).pair (basis i) (basis G.e) = z i
  rw [pair_basis,inv_e,G.right]

theorem markers (a : F) :
    let T := system G z
    T.M a ≠ T.group.e ∧ T.H a ≠ T.group.e ∧
    T.group.mul (T.M a) (T.M a) = T.group.e ∧ T.group.mul (T.H a) (T.H a) = T.group.e := by
  obtain ⟨l,r⟩ := (system G z).markers a (nonzero a)
  exact ⟨l,r,(system G z).m_two a,(system G z).h_two a⟩

theorem pair_readout (i j : F) :
    (system G z).probe i j = (system G z).center (z (G.mul i (G.inv j))) := by
  rw [System.commutator,labels]

theorem exact_relations (v : X → F) (u w : Signed (Signed X)) :
    let T := system G z
    let out := fun t => eval T.group (T.commands v) (query t)
    let valueAt := fun t => z (eval G v t)
    eval T.group out u = eval T.group out w ↔
      total valueAt (u.map Prod.fst) = total valueAt (w.map Prod.fst) := by
  simpa only [labels] using (system G z).all_relations v u w

/-- The concrete four-pass word is central even against elements
    with nontrivial shift, and has exact order two for nonzero labels. -/
theorem readout (v : X → F) (u : Signed X) :
    let T := system G z
    let out := eval T.group (T.commands v) (query u)
    (∀ x, T.group.mul out x = T.group.mul x out) ∧
    (out = T.group.e ↔ z (eval G v u) = 0) ∧ T.group.mul out out = T.group.e := by
  dsimp only
  rw [System.compiled,labels]
  refine ⟨(system G z).central _,(system G z).center_eq _ 0,?_⟩
  rw [System.center_add,twice,System.center_zero]

/-! Coordinate tests on the free binary output space. A missing label
    contributes zero, so each retained name must occur evenly. -/
section Parity
variable [DecidableEq F]

def hit (f i : F) : Bool := decide (i = f)

theorem separates (x : Free F) :
    x = 0 ↔ ∀ f, value (hit f) x = false := by
  constructor
  · rintro rfl f
    rfl
  induction x using induct with | rep w =>
  intro vanish
  apply ext
  intro R binary v
  have kill (support : List F) (v : F → R)
      (zeroOff : ∀ i ∈ w, i ∉ support → v i = 0) : value v (pack w) = 0 := by
    induction support generalizing v with
    | nil =>
      have off (i : F) (mem : i ∈ w) : v i = 0 := zeroOff i mem (by simp)
      change total v w = 0
      clear zeroOff vanish
      induction w with
      | nil => rfl
      | cons i w ih =>
        rw [total,off i (by simp),zero_left]
        exact ih (fun j h => off j (List.Mem.tail _ h))
    | cons f support ih =>
      let remove := fun i => if i = f then (0 : R) else v i
      let bit := fun b : Bool => if b then v f else (0 : R)
      have gone : value remove (pack w) = 0 := by
        apply ih
        intro i hw no
        by_cases eq : i = f
        · simp [remove,eq]
        exact (if_neg eq).trans (zeroOff i hw (by simp [eq,no]))
      have linear : ∀ a b, bit (a+b) = bit a + bit b := by
        intro a b
        change bit (xor a b) = _
        cases a <;> cases b <;> simp [bit,twice,zero,zero_left]
      have parts : v = fun i => remove i + bit (hit f i) := by
        funext i
        by_cases eq : i = f <;> simp [remove,hit,bit,eq,zero,zero_left]
      calc
        value v (pack w) = value (fun i => remove i + bit (hit f i)) (pack w) :=
          congrArg (fun h => value h (pack w)) parts
        _ = 0 := by rw [value_linear,← compose _ bit linear,vanish,gone,zero_left]; rfl
  exact kill w v (fun _ mem no => (no mem).elim)

def outputLabel : Option F → Free F
  | none => 0
  | some i => basis i

def occurs (f : F) : Option F → Bool
  | none => false
  | some i => hit f i

theorem parity (label : X → Option F) (w : List X) :
    total (fun i => outputLabel (label i)) w = 0 ↔
    ∀ f : F, total (fun i => occurs f (label i)) w = false := by
  rw [separates]
  have eq (f : F) : value (hit f) (total (fun i => outputLabel (label i)) w) =
      total (fun i => occurs f (label i)) w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [total,value_add,ih,total]
      cases label i with
      | none => rfl
      | some i => rw [outputLabel,value_basis]; rfl
  simp only [eq]


/-- XOR occurrence count for one retained label. -/
def odd (label : X → Option F) (f : F) : List X → Bool
  | [] => false
  | i :: w => xor (occurs f (label i)) (odd label f w)

omit [DecidableEq F] in
theorem batch {D : Type} [DecidableEq D] (B : Group F) (label : F → Option D)
    (v : X → F) (w : Signed (Signed X)) :
    let T := system B (fun i => outputLabel (label i))
    let out := fun t => eval T.group (T.commands v) (query t)
    eval T.group out w = T.group.e ↔
      ∀ f : D, odd (fun i => label (eval B v i)) f (w.map Prod.fst) = false := by
  have toOdd (f : D) (xs : List (Signed X)) :
      total (fun i => occurs f (label (eval B v i))) xs =
      odd (fun i => label (eval B v i)) f xs := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [total,odd,ih]; rfl
  have exactness := exact_relations B (fun i => outputLabel (label i)) v w []
  dsimp only [List.map_nil,eval,total] at exactness
  exact exactness.trans ((parity (fun i => label (eval B v i)) _).trans (by simp only [toOdd]))

end Parity

end Free

/-! Generation needs only the two spanning hypotheses beyond
    generation of the shift group by the input letters. -/
namespace System
variable (T : System G U Q) (v : X → F)

def Reach (x : State F U Q) := ∃ w, eval T.group (T.commands v) w = x

theorem join {a b : State F U Q} (l : T.Reach v a) (r : T.Reach v b) :
    T.Reach v (T.group.mul a b) := by
  obtain ⟨u,rfl⟩ := l
  obtain ⟨w,rfl⟩ := r
  exact ⟨u ++ w,eval_append _ _ _ _⟩

theorem span {R : Type} [Binary R] (d : F → R) (J : R → State F U Q)
    (base : J 0 = T.group.e) (add : ∀ a b, T.group.mul (J a) (J b) = J (a+b))
    (each : ∀ i, T.Reach v (J (d i))) (w : List F) : T.Reach v (J (total d w)) := by
  induction w with
  | nil => exact ⟨[],base.symm⟩
  | cons i w ih =>
    rw [total,← add]
    exact T.join v (each i) ih

theorem addressed_read (u : Signed X) (b : Bool) :
    eval T.group (T.commands v) (addressed u b) =
      if b then T.H (eval G v u) else T.M (eval G v u) := by
  unfold addressed group commands
  rw [eval_append,eval_append,eval_back,Action.eval_up,eval_mark]
  cases b
  · exact T.move_m _
  exact T.move_h _

open Form

theorem first_add (x y : U) :
    T.group.mul (T.action.lamp (first x)) (T.action.lamp (first y)) =
    T.action.lamp (first (x+y)) := by
  rw [group,Action.lamp_mul]
  simp only [base,first,T.form.zero_right_pair,zero]

theorem second_add (x y : U) :
    T.group.mul (T.action.lamp (second x)) (T.action.lamp (second y)) =
    T.action.lamp (second (x+y)) := by
  rw [group,Action.lamp_mul]
  simp only [base,second,T.form.zero_left_pair,zero]

theorem split_core (x y : U) (c : Q) :
    T.group.mul (T.group.mul (T.action.lamp (second y)) (T.action.lamp (first x))) (T.center c) =
    T.action.lamp (x,y,c) := by
  rw [group,center,Action.lamp_mul,Action.lamp_mul]
  simp only [base,first,second,T.form.zero_left_pair,T.form.zero_right_pair,zero,zero_left]

theorem generated (keys : ∀ a, ∃ u, eval G v u = a)
    (vectors : ∀ x, ∃ w, total T.d w = x)
    (labels : ∀ c, ∃ w, total T.name w = c)
    (s : State F U Q) : T.Reach v s := by
  obtain ⟨f,x,y,c⟩ := s
  obtain ⟨u,rfl⟩ := keys f
  obtain ⟨a,rfl⟩ := vectors x
  obtain ⟨b,rfl⟩ := vectors y
  obtain ⟨w,rfl⟩ := labels c
  have m (i : F) : T.Reach v (T.M i) := by
    obtain ⟨t,rfl⟩ := keys i
    exact ⟨addressed t false,T.addressed_read v t false⟩
  have h (i : F) : T.Reach v (T.H i) := by
    obtain ⟨t,rfl⟩ := keys i
    exact ⟨addressed t true,T.addressed_read v t true⟩
  have z (i : F) : T.Reach v (T.center (T.name i)) := by
    obtain ⟨t,rfl⟩ := keys i
    exact ⟨query t,T.compiled v t⟩
  apply Eq.mp (congrArg (T.Reach v) (T.action.split _))
  apply T.join v
  · exact ⟨up u, T.action.eval_up v _ _ u⟩
  change T.Reach v (T.action.lamp (total T.d a,total T.d b,total T.name w))
  rw [← T.split_core]
  exact T.join v (T.join v (T.span v T.d (fun i => T.action.lamp (second i)) rfl T.second_add h b)
    (T.span v T.d (fun i => T.action.lamp (first i)) rfl T.first_add m a))
    (T.span v T.name T.center rfl T.center_add z w)

end System

theorem generated (G : Group F) (z : F → Q) (v : X → F) (keys : ∀ a, ∃ u, eval G v u = a)
    (labels : ∀ c, ∃ w, total z w = c) (s : State F (Free F) Q) :
    ∃ w, eval (Free.system G z).group ((Free.system G z).commands v) w = s := by
  have eq : (Free.system G z).name = z := funext (Free.labels G z)
  exact (Free.system G z).generated v keys Free.spans (by rw [eq]; exact labels) s

/-! Necessary conditions in an arbitrary host and transport to a
    larger host under an explicitly center-preserving embedding. -/
def Central (H : Group U) (x : U) := ∀ y, H.mul x y = H.mul y x

section Necessity

variable {D : Type} (H : Group D)
def bracket (x h : D) := H.mul (H.mul (H.inv x) (H.inv h)) (H.mul x h)

theorem central_square (x h : D) (guard : H.mul h h = H.e)
    (fixed : Central H (bracket H x h)) :
    H.mul (bracket H x h) (bracket H x h) = H.e := by
  let t := H.mul (H.mul (H.inv x) h) x
  have sq : H.mul t t = H.e := by
    dsimp [t]
    rw [H.assoc _ x,← H.assoc x,← H.assoc x,H.rinv,H.left,
      ← H.assoc, H.assoc (H.inv x) h h,guard,H.right,H.linv]
  have as_pair : bracket H x h = H.mul t h := by
    rw [bracket,inv_only H _ _ guard,← H.assoc]
  have commute := fixed h
  rw [as_pair,H.assoc,guard,H.right] at commute
  rw [as_pair,H.assoc t h,← commute,sq]

theorem central_commutator (x y : D) (cx : Central H x) :
    bracket H x y = H.e := by
  rw [bracket,cx,← H.assoc,H.assoc (H.inv x),H.linv,H.right,H.linv]

end Necessity

section Transport

variable {D E : Type} {B : Group D} {H : Group E} (j : Embedding B H)

def PreservesCenter := ∀ x, Central B x → Central H (j.send x)

theorem transport (v : X → D) (s t : Signed X) :
    eval H (fun x => j.send (v x)) s = eval H (fun x => j.send (v x)) t ↔
    eval B v s = eval B v t := by
  rw [j.evaluate,j.evaluate]
  exact ⟨j.inj _ _,congrArg j.send⟩

theorem transported_readout (G : Group F) (z : F → Q)
    (embed : Embedding (Free.system G z).group H) (center : PreservesCenter embed)
    (v : X → F) (u : Signed X) :
    let out := eval H (fun x => embed.send ((Free.system G z).commands v x)) (query u)
    Central H out ∧ (out = H.e ↔ z (eval G v u) = 0) ∧ H.mul out out = H.e := by
  obtain ⟨fixed,eq,two⟩ := Free.readout G z v u
  dsimp only
  rw [embed.evaluate]
  refine ⟨center _ fixed,?_,?_⟩
  · rw [← eq,← embed.unit]
    exact ⟨embed.inj _ _,congrArg _⟩
  rw [← embed.product,two,embed.unit]

end Transport

end CentralPairs
