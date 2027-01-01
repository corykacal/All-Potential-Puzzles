/-!
Generatorwise inversion is the exact obstruction to a two-involution
probe with a prescribed word kernel. Prepend ThreePass.lean and check
using lean -j1 --stdin.

The address group F and the output group Q may be infinite. Words may
contain negative letters. Necessity needs only h squared equal to one.
The two-layer witness gives a concrete unrestricted function group with
shifts, a faithful copy of the address group and a faithful copy of the
output group. No presentation or algorithm for the host is needed.
-/

namespace ProbeInversion
open ThreePass ThreePass.Group

variable {G Q F X : Type} [Group G] [Group Q] [Group F]

theorem inv_only (a b : G) (h : a*b = 1) : inv a = b :=
  cancel_left ((rinv a).trans h.symm)

theorem inv_one : inv (1 : G) = 1 := inv_only 1 1 (left _)

theorem inv_inv (x : G) : inv (inv x) = x := inv_only _ _ (linv _)

theorem inv_mul (a b : G) : inv (a*b) = inv b * inv a := by
  apply inv_only
  rw [← assoc,assoc a b,rinv,right,rinv]

def conj (x g : G) := inv g * x * g

def comm (x h : G) := inv x * conj x h

theorem conj_mul (x y g : G) : conj (x*y) g = conj x g * conj y g := by
  simp only [conj,assoc]
  rw [← assoc g (inv g),rinv,left]

theorem conj_one (g : G) : conj 1 g = 1 := by rw [conj,right,linv]

theorem conj_inv (x g : G) : conj (inv x) g = inv (conj x g) := by
  simp only [conj,inv_mul,inv_inv,assoc]

theorem conj_twice (x : G) {h : G} (sq : h*h = 1) : conj (conj x h) h = x := by
  rw [conj,conj,inv_only h h sq,← assoc,← assoc,sq,left,assoc,sq,right]

theorem comm_inverse (x : G) {h : G} (sq : h*h = 1) :
    conj (comm x h) h = inv (comm x h) := by
  rw [comm,conj_mul,conj_inv,conj_twice x sq,inv_mul,inv_inv]

theorem comm_sq {x h : G} (xx : x*x = 1) (hh : h*h = 1) :
    comm x h = x*h*(x*h) := by
  simp only [comm,conj,inv_only x x xx,inv_only h h hh,assoc]

abbrev Word (X : Type) := List (X × Bool)

def eval (z : X → Q) : Word X → Q
  | [] => 1
  | (x,b)::w => (if b then inv (z x) else z x) * eval z w

/-- Toggle each sign, retaining the order of the letters. -/
def flip (w : Word X) : Word X := w.map (fun t => (t.1,!t.2))

def Stable (z : X → Q) := ∀ w, eval z (flip w) = 1 ↔ eval z w = 1

def SameKernel (z : X → Q) (y : X → G) := ∀ w, eval z w = 1 ↔ eval y w = 1

theorem double_flip (w : Word X) : flip (flip w) = w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨x,b⟩ := t
    change (x,!(!b)) :: flip (flip w) = _
    rw [ih,Bool.not_not]

theorem eval_append (z : X → Q) (w v : Word X) : eval z (w++v) = eval z w * eval z v := by
  induction w with
  | nil => simp [eval,left]
  | cons t w ih =>
    obtain ⟨x,b⟩ := t
    rw [List.cons_append,eval,ih,eval,assoc]

theorem eval_reverse (z : X → Q) (w : Word X) :
    eval z (flip w.reverse) = inv (eval z w) := by
  induction w with
  | nil => simp [flip,eval,inv_one]
  | cons t w ih =>
    obtain ⟨x,b⟩ := t
    have eq : flip ((x,b)::w).reverse = flip w.reverse ++ [(x,!b)] := by simp [flip]
    rw [eq,eval_append,ih,eval,eval,eval,right,inv_mul]
    cases b <;> simp [inv_inv]

theorem conjugated_word (x : X → G) {h : G} (hh : h*h = 1) (w : Word X) :
    eval (fun i => comm (x i) h) (flip w) = conj (eval (fun i => comm (x i) h) w) h := by
  induction w with
  | nil => simp [flip,eval,conj_one]
  | cons t w ih =>
    obtain ⟨i,b⟩ := t
    change eval _ ((i,!b)::flip w) = _
    rw [eval,eval,conj_mul,ih]
    cases b <;> simp only [Bool.not_true,Bool.not_false,if_true,if_false,
      Bool.false_eq_true,conj_inv,comm_inverse _ hh,inv_inv]

theorem necessary (z : X → Q) (x : X → G) {h : G} (hh : h*h = 1)
    (same : SameKernel z (fun i => comm (x i) h)) : Stable z := by
  intro w
  rw [same,same,conjugated_word x hh]
  constructor
  · intro eq
    rw [← conj_twice (eval (fun i => comm (x i) h) w) hh,eq,conj_one]
  · intro eq
    rw [eq,conj_one]

/-! Descent from words to elements of Q. -/

theorem test_equality (z : X → Q) (w v : Word X) :
    eval z (w ++ flip v.reverse) = 1 ↔ eval z w = eval z v := by
  rw [eval_append,eval_reverse]
  exact ⟨fun eq => cancel_right (eq.trans (rinv _).symm),fun eq => by rw [eq,rinv]⟩

theorem flipped_equality {z : X → Q} (stable : Stable z) (w v : Word X) :
    eval z (flip w) = eval z (flip v) ↔ eval z w = eval z v := by
  have eq : flip (w ++ flip v.reverse) = flip w ++ flip (flip v).reverse := by
    have rev : (flip v).reverse = flip v.reverse := by simp [flip,List.map_reverse]
    rw [rev]
    simp only [flip,List.map_append]
  rw [← test_equality,← eq,stable,test_equality]

def Generates (z : X → Q) := ∀ a, ∃ w, eval z w = a

structure Inversion (z : X → Q) where
  act : Q → Q
  product : ∀ a b, act (a*b) = act a * act b
  twice : ∀ a, act (act a) = a
  named : ∀ i, act (z i) = inv (z i)

theorem descend {z : X → Q} (gen : Generates z) (stable : Stable z) :
    Nonempty (Inversion z) := by
  obtain ⟨choose,spec⟩ := Classical.skolem.mp gen
  let f (a : Q) := eval z (flip (choose a))
  have word (w : Word X) : f (eval z w) = eval z (flip w) :=
    (flipped_equality stable _ _).mpr (spec _)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro a b
    have eq := word (choose a ++ choose b)
    have app : flip (choose a ++ choose b) = flip (choose a) ++ flip (choose b) :=
      by simp only [flip,List.map_append]
    rw [eval_append,spec,spec,app,eval_append] at eq
    exact eq
  · intro a
    change f (eval z (flip (choose a))) = a
    rw [word,double_flip,spec]
  · intro i
    have eq := word [(i,false)]
    simp only [flip,List.map_cons,List.map_nil,eval,if_true,if_false,
      Bool.false_eq_true,Bool.not_false,right] at eq
    exact eq

structure Embedding (Q G : Type) [Group Q] [Group G] where
  send : Q → G
  unit : send 1 = 1
  product : ∀ a b, send (a*b) = send a * send b
  inj : ∀ a b, send a = send b → a = b

namespace Embedding
variable (j : Embedding Q G)

theorem inverse (a : Q) : j.send (inv a) = inv (j.send a) := by
  symm
  apply inv_only
  rw [← j.product,rinv,j.unit]

theorem word (z : X → Q) (w : Word X) :
    j.send (eval z w) = eval (fun i => j.send (z i)) w := by
  induction w with
  | nil => exact j.unit
  | cons t w ih =>
    obtain ⟨x,b⟩ := t
    cases b <;> simp only [eval,if_true,if_false,Bool.false_eq_true,j.product,j.inverse,ih]

theorem kernel (z : X → Q) : SameKernel z (fun i => j.send (z i)) := by
  intro w
  rw [← j.word]
  exact ⟨fun eq => by rw [eq,j.unit],fun h => j.inj _ _ (h.trans j.unit.symm)⟩

end Embedding

/-! Right permutations. Multiplication applies the left factor first. -/

structure Perm (X : Type) where
  run : X → X
  undo : X → X
  restore : ∀ x, undo (run x) = x
  recover : ∀ x, run (undo x) = x

namespace Perm

theorem ext {a b : Perm X} (eq : ∀ x, a.run x = b.run x) : a = b := by
  have e := funext eq
  have f : a.undo = b.undo := by
    funext x
    calc
      a.undo x = a.undo (b.run (b.undo x)) := by rw [b.recover]
      _ = b.undo x := by rw [← eq,a.restore]
  cases a; cases b
  simp only at e f
  cases e; cases f; rfl

instance : Group (Perm X) where
  ofNat := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  mul := fun a b => ⟨fun x => b.run (a.run x),fun x => a.undo (b.undo x),
    fun _ => by simp only [b.restore,a.restore],
    fun _ => by simp only [a.recover,b.recover]⟩
  inv := fun a => ⟨a.undo,a.run,a.recover,a.restore⟩
  assoc := fun _ _ _ => ext (fun _ => rfl)
  left := fun _ => ext (fun _ => rfl)
  right := fun _ => ext (fun _ => rfl)
  linv := fun a => ext a.recover
  rinv := fun a => ext a.restore

theorem mul_run (a b : Perm X) (x : X) : (a*b).run x = b.run (a.run x) := rfl

end Perm

abbrev Layers (Q : Type) := Perm (Q × Bool)

/-- Faithful right translation on both layers. -/
def regular : Embedding Q (Layers Q) where
  send := fun a => ⟨fun p => (p.1*a,p.2),fun p => (p.1*inv a,p.2),
    fun p => by simp only [assoc,rinv,right],fun p => by simp only [assoc,linv,right]⟩
  unit := Perm.ext (fun p => by simp only [right]; rfl)
  product := fun _ _ => Perm.ext (fun p => by
    rw [Perm.mul_run]
    simp only [assoc])
  inj := by
    intro a b eq
    have e : 1*a = 1*b := congrArg (fun p : Layers Q => (p.run (1,false)).1) eq
    rwa [left,left] at e

def r (a : Q) : Layers Q where
  run := fun p => if p.2 then (p.1*a,false) else (p.1,true)
  undo := fun p => if p.2 then (p.1,false) else (p.1*inv a,true)
  restore := by rintro ⟨x,b⟩; cases b <;> simp [assoc,rinv,right]
  recover := by rintro ⟨x,b⟩; cases b <;> simp [assoc,linv,right]

theorem r_square (a : Q) : r a * r a = regular.send a := by
  apply Perm.ext
  rintro ⟨x,b⟩
  rw [Perm.mul_run]
  cases b <;> rfl

variable {z : X → Q} (I : Inversion z)

def H : Layers Q where
  run := fun p => (I.act p.1,!p.2)
  undo := fun p => (I.act p.1,!p.2)
  restore := fun p => by simp [I.twice]
  recover := fun p => by simp [I.twice]

theorem H_square : H I * H I = 1 := by
  apply Perm.ext
  intro p
  rw [Perm.mul_run]
  change (I.act (I.act p.1),!(!p.2)) = p
  simp [I.twice]

theorem reflected (i : X) : H I * r (z i) * H I = inv (r (z i)) := by
  apply Perm.ext
  rintro ⟨x,b⟩
  rw [Perm.mul_run,Perm.mul_run]
  change (H I).run ((r (z i)).run ((H I).run (x,b))) = (r (z i)).undo (x,b)
  cases b <;> simp [H,r,I.twice,I.product,I.named]

def t (i : X) := r (z i) * H I

theorem t_square (i : X) : t I i * t I i = 1 := by
  rw [t,assoc,← assoc (H I),reflected,rinv]

theorem read_layer (i : X) : comm (t I i) (H I) = regular.send (z i) := by
  rw [comm_sq (t_square I i) (H_square I),t,assoc _ (H I) (H I),H_square,right,r_square]

/-! A right shift of functions, with a single distinguished coordinate. -/

structure Wreath (F G : Type) where
  idx : F
  lamp : F → G

namespace Wreath

omit [Group G] [Group F] in
theorem ext {a b : Wreath F G} (e : a.idx = b.idx) (f : ∀ x, a.lamp x = b.lamp x) :
    a = b := by
  have h := funext f
  cases a; cases b
  simp only at e h
  cases e; cases h; rfl

instance : Group (Wreath F G) where
  ofNat := ⟨1,fun _ => 1⟩
  mul := fun a b => ⟨a.idx*b.idx,fun x => a.lamp (x*inv b.idx) * b.lamp x⟩
  inv := fun a => ⟨inv a.idx,fun x => inv (a.lamp (x*a.idx))⟩
  assoc := fun a b c => ext (assoc _ _ _) (fun x => by
    change a.lamp (x*inv c.idx*inv b.idx) * b.lamp (x*inv c.idx) * c.lamp x =
      a.lamp (x*inv (b.idx*c.idx)) * (b.lamp (x*inv c.idx)*c.lamp x)
    rw [inv_mul,assoc,assoc])
  left := fun _ => ext (left _) (fun _ => left _)
  right := fun a => ext (right _) (fun x => by
    change a.lamp (x*inv 1) * 1 = a.lamp x
    rw [inv_one,right,right])
  linv := fun a => ext (linv _) (fun x => by
    change inv (a.lamp (x*inv a.idx*a.idx)) * a.lamp x = 1
    rw [assoc,linv,right,linv])
  rinv := fun a => ext (rinv _) (fun x => by
    change a.lamp (x*inv (inv a.idx)) * inv (a.lamp (x*a.idx)) = 1
    rw [inv_inv,rinv])

theorem mul_idx (a b : Wreath F G) : (a*b).idx = a.idx*b.idx := rfl

theorem mul_lamp (a b : Wreath F G) (x : F) :
    (a*b).lamp x = a.lamp (x*inv b.idx) * b.lamp x := rfl

def key : Embedding F (Wreath F G) where
  send := fun a => ⟨a,fun _ => 1⟩
  unit := rfl
  product := fun _ _ => ext rfl (fun _ => (left _).symm)
  inj := fun _ _ eq => congrArg idx eq

def base (f : F → G) : Wreath F G := ⟨1,f⟩

theorem base_one : base (fun _ : F => (1 : G)) = 1 := rfl

theorem base_mul (f g : F → G) :
    base f * base g = base (fun x => f x * g x) := by
  apply ext (left _)
  intro x
  rw [mul_lamp]
  simp only [base,inv_one,right]

theorem base_square (f : F → G) (sq : ∀ x, f x * f x = 1) :
    base f * base f = 1 := by
  rw [base_mul]
  simp only [sq,base_one]

theorem shift (f : F → G) (u : F) :
    conj (base f) (key.send u) = base (fun x => f (x * inv u)) := by
  rw [conj]
  apply ext
  · rw [mul_idx,mul_idx]
    change inv u * 1 * u = 1
    rw [right,linv]
  intro x
  rw [mul_lamp,mul_lamp]
  change inv (1 : G) * f (x * inv u) * 1 = _
  rw [inv_one,left,right]
  rfl

variable [DecidableEq F]

def anchor : Embedding G (Wreath F G) where
  send := fun g => base (fun x => if x = 1 then g else 1)
  unit := by simp only [ite_self,base_one]
  product := by
    intro a b
    rw [base_mul]
    apply congrArg base
    funext x
    by_cases e : x = 1 <;> simp [e,left]
  inj := by
    intro a b eq
    have e := congrArg (fun w : Wreath F G => w.lamp 1) eq
    simpa [base] using e

/-- A probe supported at the identity coordinate, for arbitrary
    group-valued lamp functions whose values square to one. -/
theorem isolate (f : F → G) (on : ∀ x, f x*f x = 1) (h : G) (hh : h*h = 1) (u : F) :
    comm (conj (base f) (key.send u)) (anchor.send h) =
      anchor.send (comm (f (inv u)) h) := by
  have s : anchor.send h * (anchor.send h : Wreath F G) = 1 := by
    rw [← anchor.product,hh,anchor.unit]
  rw [shift,comm_sq (base_square _ (fun x => on _)) s,comm_sq (on _) hh]
  simp only [anchor,base_mul]
  apply congrArg base
  funext x
  by_cases hx : x = 1
  · simp only [hx,if_true,left]
  · simp only [if_neg hx,right,on]

end Wreath

/-! Two independent parity coordinates keep both markers nontrivial
    even if the requested group is trivial. Commutators ignore them. -/

structure Tagged (G : Type) where
  val : G
  a : Bool
  b : Bool

namespace Tagged

private theorem parity (a b c : Bool) :
    xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> decide

instance : Group (Tagged G) where
  ofNat := ⟨1,false,false⟩
  mul := fun x y => ⟨x.val*y.val,xor x.a y.a,xor x.b y.b⟩
  inv := fun x => ⟨inv x.val,x.a,x.b⟩
  assoc := by
    intro x y z
    change (⟨x.val*y.val*z.val,xor (xor x.a y.a) z.a,xor (xor x.b y.b) z.b⟩ : Tagged G) =
      ⟨x.val*(y.val*z.val),xor x.a (xor y.a z.a),xor x.b (xor y.b z.b)⟩
    rw [assoc,parity,parity]
  left := by
    rintro ⟨x,a,b⟩
    change (⟨1*x,xor false a,xor false b⟩ : Tagged G) = _
    simp [left]
  right := by
    rintro ⟨x,a,b⟩
    change (⟨x*1,xor a false,xor b false⟩ : Tagged G) = _
    simp [right]
  linv := by
    rintro ⟨x,a,b⟩
    change (⟨inv x*x,xor a a,xor b b⟩ : Tagged G) = ⟨1,false,false⟩
    simp [linv]
  rinv := by
    rintro ⟨x,a,b⟩
    change (⟨x*inv x,xor a a,xor b b⟩ : Tagged G) = ⟨1,false,false⟩
    simp [rinv]

def plain : Embedding G (Tagged G) where
  send := fun x => ⟨x,false,false⟩
  unit := rfl
  product := fun _ _ => rfl
  inj := fun _ _ eq => congrArg val eq

theorem square {x : G} (sq : x*x = 1) (a b : Bool) :
    (⟨x,a,b⟩ : Tagged G)*⟨x,a,b⟩ = 1 := by
  change (⟨x*x,xor a a,xor b b⟩ : Tagged G) = ⟨1,false,false⟩
  simp [sq]

theorem probe (x y u : G) :
    comm (conj (⟨x,true,false⟩ : Tagged G) (plain.send u)) ⟨y,false,true⟩ =
      plain.send (comm (conj x u) y) := rfl

end Tagged

def Embedding.thenMap {A : Type} [Group A] (j : Embedding Q G) (k : Embedding G A) :
    Embedding Q A where
  send := fun x => k.send (j.send x)
  unit := by simp only [j.unit,k.unit]
  product := by intro x y; simp only [j.product,k.product]
  inj := fun x y eq => j.inj x y (k.inj _ _ eq)

structure Witness (z : F → Q) (A : Type) [Group A] where
  address : Embedding F A
  target : Embedding Q A
  m : A
  h : A
  first : m*m = 1
  second : h*h = 1
  proper : m ≠ 1 ∧ h ≠ 1 ∧ m ≠ h
  value : ∀ u, comm (conj m (address.send u)) h = target.send (z u)

abbrev Host (F Q : Type) := Tagged (Wreath F (Layers Q))

variable {v : F → Q}

def witness [DecidableEq F] (J : Inversion v) : Witness v (Host F Q) where
  address := Wreath.key.thenMap Tagged.plain
  target := (regular.thenMap Wreath.anchor).thenMap Tagged.plain
  m := ⟨Wreath.base (fun x => t J (inv x)),true,false⟩
  h := ⟨Wreath.anchor.send (H J),false,true⟩
  first := Tagged.square (Wreath.base_square _ (fun _ => t_square J _)) _ _
  second := by
    apply Tagged.square
    rw [← Wreath.anchor.product,H_square,Wreath.anchor.unit]
  proper := ⟨fun eq => Bool.noConfusion (congrArg Tagged.a eq),
    fun eq => Bool.noConfusion (congrArg Tagged.b eq),
    fun eq => Bool.noConfusion (congrArg Tagged.a eq)⟩
  value := by
    intro u
    rw [Embedding.thenMap,Tagged.probe,Wreath.isolate _ (fun _ => t_square J _) _ (H_square J)]
    simp only [inv_inv,read_layer]
    rfl

namespace Witness

variable (W : Witness v G)

def out (u : F) := comm (conj W.m (W.address.send u)) W.h

theorem square (u : F) :
    let p := conj W.m (W.address.send u) * W.h
    p*p = W.target.send (v u) := by
  have s : conj W.m (W.address.send u) * conj W.m (W.address.send u) = 1 := by
    rw [← conj_mul,W.first,conj_one]
  exact (comm_sq s W.second).symm.trans (W.value u)

theorem evaluate (w : Word F) :
    eval W.out w = W.target.send (eval v w) := by
  have eq : W.out = fun u => W.target.send (v u) := funext W.value
  rw [eq,W.target.word]

theorem same : SameKernel v W.out := by
  intro w
  rw [W.evaluate]
  exact ⟨fun eq => by rw [eq,W.target.unit],
    fun eq => W.target.inj _ _ (eq.trans W.target.unit.symm)⟩

theorem equations (w t : Word F) :
    eval W.out w = eval W.out t ↔ eval v w = eval v t := by
  rw [W.evaluate,W.evaluate]
  exact ⟨W.target.inj _ _,congrArg _⟩

end Witness

theorem witness_iff (gen : Generates v) :
    Nonempty (Witness v (Host F Q)) ↔ Stable v := by
  constructor
  · rintro ⟨W⟩
    exact necessary v (fun u => conj W.m (W.address.send u)) W.second W.same
  intro stable
  obtain ⟨J⟩ := descend gen stable
  letI := Classical.typeDecidableEq F
  exact ⟨witness J⟩

/-! If the target has unused elements, first take the subgroup
    generated by the named values. -/

def Span (z : X → Q) := {a : Q // ∃ w, eval z w = a}

instance : Group (Span z) where
  ofNat := ⟨1,[],rfl⟩
  mul := fun a b => ⟨a.val*b.val,by
    obtain ⟨u,hu⟩ := a.property
    obtain ⟨w,hw⟩ := b.property
    exact ⟨u++w,by rw [eval_append,hu,hw]⟩⟩
  inv := fun a => ⟨inv a.val,by
    obtain ⟨u,hu⟩ := a.property
    exact ⟨flip u.reverse,by rw [eval_reverse,hu]⟩⟩
  assoc := fun a b c => Subtype.ext (assoc a.val b.val c.val)
  left := fun a => Subtype.ext (left a.val)
  right := fun a => Subtype.ext (right a.val)
  linv := fun a => Subtype.ext (linv a.val)
  rinv := fun a => Subtype.ext (rinv a.val)

def inclusion (z : X → Q) : Embedding (Span z) Q where
  send := fun a => a.val
  unit := rfl
  product := fun _ _ => rfl
  inj := fun _ _ => Subtype.ext

def inside (z : X → Q) (x : X) : Span z :=
  ⟨z x,[(x,false)],by simp [eval,right]⟩

theorem span_generated (z : X → Q) : Generates (inside z) := by
  intro a
  obtain ⟨w,hw⟩ := a.property
  refine ⟨w,(inclusion z).inj _ _ ?_⟩
  rw [Embedding.word]
  exact hw

theorem span_kernel (z : X → Q) : SameKernel (inside z) z :=
  (inclusion z).kernel (inside z)

def Realized (v : F → Q) (A : Type) [Group A] :=
  ∃ (j : Embedding F A) (m h : A), m*m = 1 ∧ h*h = 1 ∧ m ≠ 1 ∧ h ≠ 1 ∧ m ≠ h ∧
    SameKernel v (fun u => comm (conj m (j.send u)) h)

theorem obstruction (A : Type) [Group A] (yes : Realized v A) : Stable v := by
  obtain ⟨j,m,_,_,hh,_,_,_,same⟩ := yes
  exact necessary v (fun u => conj m (j.send u)) hh same

theorem kernel_iff (v : F → Q) :
    Realized v (Host F (Span v)) ↔ Stable v := by
  refine ⟨obstruction _,?_⟩
  intro stable
  have s : Stable (inside v) := by
    intro w
    rw [span_kernel,span_kernel,stable]
  obtain ⟨W⟩ := (witness_iff (span_generated v)).mpr s
  refine ⟨W.address,W.m,W.h,W.first,W.second,W.proper.1,W.proper.2.1,W.proper.2.2,?_⟩
  intro w
  exact ((span_kernel v) w).symm.trans (W.same w)

theorem criterion (v : F → Q) :
    (∃ (A : Type) (S : Group A), letI := S; Realized v A) ↔ Stable v := by
  constructor
  · rintro ⟨A,S,yes⟩
    letI := S
    exact obstruction A yes
  exact fun stable => ⟨Host F (Span v),inferInstance,(kernel_iff v).mpr stable⟩

/-! Only some addresses may be queried. Repeated addresses are allowed
    exactly when they request the same group element. -/

def Consistent (a : X → F) (z : X → Q) :=
  ∀ i j, a i = a j → z i = z j

def AtAddresses (a : X → F) (z : X → Q) (A : Type) [Group A] :=
  ∃ (j : Embedding F A) (m h : A), m*m = 1 ∧ h*h = 1 ∧ m ≠ 1 ∧ h ≠ 1 ∧ m ≠ h ∧
    SameKernel z (fun i => comm (conj m (j.send (a i))) h)

theorem letters_agree {y : X → G} (same : SameKernel z y) (i j : X) :
    z i = z j ↔ y i = y j := by
  have eq : eval z [(i,false)] = eval z [(j,false)] ↔
      eval y [(i,false)] = eval y [(j,false)] := by
    rw [← test_equality,← test_equality y,same]
  simpa [eval,right] using eq

theorem address_necessary {a : X → F} (A : Type) [Group A]
    (yes : AtAddresses a z A) : Stable z ∧ Consistent a z := by
  obtain ⟨j,m,h,_,hh,_,_,_,same⟩ := yes
  refine ⟨necessary z (fun i => conj m (j.send (a i))) hh same,?_⟩
  intro i k eq
  exact (letters_agree same i k).mpr (by rw [eq])

omit [Group F] in
theorem extend {a : X → F} (consistent : Consistent a z) (J : Inversion z) :
    ∃ v : F → Q, (∀ i, v (a i) = z i) ∧ Nonempty (Inversion v) := by
  have choose (f : F) : ∃ b : Q, (∀ i, a i = f → b = z i) ∧ J.act b = inv b := by
    by_cases used : ∃ i, a i = f
    · obtain ⟨i,hi⟩ := used
      exact ⟨z i,fun k hk => consistent i k (hi.trans hk.symm),J.named i⟩
    have unit : J.act 1 = 1 := by
      apply cancel_left (z := J.act 1)
      rw [← J.product,right,right]
    exact ⟨1,fun i eq => False.elim (used ⟨i,eq⟩),unit.trans inv_one.symm⟩
  obtain ⟨v,hv⟩ := Classical.skolem.mp choose
  exact ⟨v,fun i => (hv _).1 i rfl,⟨⟨J.act,J.product,J.twice,fun f => (hv f).2⟩⟩⟩

theorem address_sufficient {a : X → F} (stable : Stable z) (consistent : Consistent a z) :
    AtAddresses a z (Host F (Span z)) := by
  have s : Stable (inside z) := by
    intro w
    rw [span_kernel,span_kernel,stable]
  have c : Consistent a (inside z) :=
    fun i j eq => (inclusion z).inj _ _ (consistent i j eq)
  obtain ⟨J⟩ := descend (span_generated z) s
  obtain ⟨v,hv,⟨R⟩⟩ := extend c J
  letI := Classical.typeDecidableEq F
  let W := witness R
  refine ⟨W.address,W.m,W.h,W.first,W.second,W.proper.1,W.proper.2.1,W.proper.2.2,?_⟩
  have eq : (fun i => comm (conj W.m (W.address.send (a i))) W.h) =
      fun i => W.target.send (inside z i) := by
    funext i
    rw [W.value,hv]
  rw [eq]
  intro w
  exact ((span_kernel z) w).symm.trans (W.target.kernel (inside z) w)

theorem address_iff (a : X → F) (z : X → Q) :
    (∃ (A : Type) (S : Group A), letI := S; AtAddresses a z A) ↔
      Stable z ∧ Consistent a z := by
  constructor
  · rintro ⟨A,S,yes⟩
    letI := S
    exact address_necessary A yes
  exact fun h => ⟨Host F (Span z),inferInstance,address_sufficient h.1 h.2⟩

/-! Two immediate checks on the inversion criterion. -/

theorem automatic (z : X → Q) (sq : ∀ i, z i * z i = 1) : Stable z := by
  have eq (w : Word X) : eval z (flip w) = eval z w := by
    induction w with
    | nil => rfl
    | cons t w ih =>
      obtain ⟨i,b⟩ := t
      change eval z ((i,!b)::flip w) = _
      rw [eval,eval,ih,inv_only _ _ (sq i)]
      cases b <;> rfl
  intro w
  rw [eq]

/-- Inversion in the same order is genuinely restrictive. If one
    marked value is the product of two others, those two must commute. -/
theorem product_obstruction (stable : Stable z) {i j k : X} (eq : z k = z i * z j) :
    z i * z j = z j * z i := by
  have e : eval z [(k,false)] = eval z [(i,false),(j,false)] := by
    simpa only [eval,if_false,Bool.false_eq_true,right] using eq
  have f := (flipped_equality stable _ _).mpr e
  simp only [flip,List.map_cons,List.map_nil,Bool.not_false,eval,if_true,right] at f
  rw [eq,inv_mul] at f
  simpa only [inv_mul,inv_inv] using congrArg inv f

end ProbeInversion
