prelude
import Init

/-!
A fixed projection diagram. No finiteness or antisymmetry is needed
for the algebra. The ambient group and faithful homomorphism at each
object are supplied. This file does not construct a universal group,
a finite presentation, a word algorithm or a physical housing.
-/
namespace UniversalPanel

structure Group where
  carrier : Type
  e : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left : ∀ a, mul e a = a
  right : ∀ a, mul a e = a
  linv : ∀ a, mul (inv a) a = e
  rinv : ∀ a, mul a (inv a) = e

structure Hom (G H : Group) where
  send : G.carrier → H.carrier
  unit : send G.e = H.e
  mul : ∀ x y, send (G.mul x y) = H.mul (send x) (send y)

variable {G H U : Group} {P X I : Type}

def Faithful (f : Hom G H) := ∀ x y, f.send x = f.send y → x = y

theorem Hom.inv (f : Hom G H) (x : G.carrier) :
    f.send (G.inv x) = H.inv (f.send x) := by
  calc
    f.send (G.inv x) = H.mul (H.mul (H.inv (f.send x)) (f.send x)) (f.send (G.inv x)) := by
      rw [H.linv,H.left]
    _ = H.inv (f.send x) := by rw [H.assoc,← f.mul,G.rinv,f.unit,H.right]

def Group.pow (G : Group) (x : G.carrier) : Nat → G.carrier
  | 0 => G.e
  | k+1 => G.mul x (Group.pow G x k)

/-- Order zero denotes infinite order. -/
def Group.Order (G : Group) (x : G.carrier) (m : Nat) :=
  (m ≠ 0 → G.pow x m = G.e) ∧
    ∀ k, 0 < k → G.pow x k = G.e → m ≠ 0 ∧ m ≤ k

def Group.word (G : Group) (v : X → G.carrier) : List (X × Bool) → G.carrier
  | [] => G.e
  | (x,neg)::l => G.mul (if neg then G.inv (v x) else v x) (Group.word G v l)

theorem Hom.pow (f : Hom G H) (x : G.carrier) (k : Nat) :
    f.send (G.pow x k) = H.pow (f.send x) k := by
  induction k with
  | zero => exact f.unit
  | succ k ih => rw [Group.pow,f.mul,ih,Group.pow]

theorem Hom.word (f : Hom G H) (v : X → G.carrier) (w : List (X × Bool)) :
    f.send (G.word v w) = H.word (fun x => f.send (v x)) w := by
  induction w with
  | nil => exact f.unit
  | cons a w ih =>
    obtain ⟨x,neg⟩ := a
    cases neg <;> simp [Group.word,f.mul,f.inv,ih]

theorem word_append (G : Group) (v : X → G.carrier) (w l : List (X × Bool)) :
    G.word v (w++l) = G.mul (G.word v w) (G.word v l) := by
  induction w with
  | nil => simp [Group.word,G.left]
  | cons a w ih =>
    obtain ⟨x,neg⟩ := a
    rw [show ((x,neg)::w)++l = (x,neg)::(w++l) from rfl,Group.word,ih,Group.word,G.assoc]

theorem Hom.power_iff (f : Hom G H) (inj : Faithful f) (x : G.carrier) (k : Nat) :
    H.pow (f.send x) k = H.e ↔ G.pow x k = G.e := by
  rw [← f.pow,← f.unit]
  exact ⟨inj _ _,congrArg f.send⟩

theorem Hom.order_iff (f : Hom G H) (inj : Faithful f) (x : G.carrier) (m : Nat) :
    H.Order (f.send x) m ↔ G.Order x m := by
  simp only [Group.Order,f.power_iff inj]

def product (U : Group) (I : Type) : Group where
  carrier := I → U.carrier
  e := fun _ => U.e
  mul := fun x y i => U.mul (x i) (y i)
  inv := fun x i => U.inv (x i)
  assoc := fun _ _ _ => funext fun _ => U.assoc _ _ _
  left := fun _ => funext fun _ => U.left _
  right := fun _ => funext fun _ => U.right _
  linv := fun _ => funext fun _ => U.linv _
  rinv := fun _ => funext fun _ => U.rinv _

def evaluation (U : Group) (i : I) : Hom (product U I) U where
  send := fun x => x i
  unit := rfl
  mul := fun _ _ => rfl

structure Shape (P : Type) where
  le : P → P → Prop
  refl : ∀ p, le p p
  trans : ∀ {p q r}, le p q → le q r → le p r

structure Diagram (S : Shape P) where
  obj : P → Group
  map : ∀ {p q}, S.le p q → Hom (obj p) (obj q)
  ident : ∀ p x, (map (S.refl p)).send x = x
  comp : ∀ {p q r} (h : S.le p q) (k : S.le q r) x,
    (map k).send ((map h).send x) = (map (S.trans h k)).send x

variable {S : Shape P} {p q r : P} {D : Diagram S}
abbrev Upper (S : Shape P) (p : P) := { q : P // S.le p q }

def forget (U : Group) (h : S.le p q) :
    Hom (product U (Upper S p)) (product U (Upper S q)) where
  send := fun x i => x ⟨i.val,S.trans h i.property⟩
  unit := rfl
  mul := fun _ _ => rfl

def panel (S : Shape P) (U : Group) : Diagram S where
  obj := fun p => product U (Upper S p)
  map := fun h => forget U h
  ident := fun _ _ => rfl
  comp := fun _ _ _ => rfl

def restrict (S : Shape P) (U : Group) (p : P) :
    Hom (product U P) ((panel S U).obj p) where
  send := fun x i => x i.val
  unit := rfl
  mul := fun _ _ => rfl

theorem restrict_natural (U : Group) (h : S.le p q) (x : P → U.carrier) :
    ((panel S U).map h).send ((restrict S U p).send x) = (restrict S U q).send x := rfl

/-- Any compatible family on the fixed panel comes from exactly one
    tuple at the base, even if P has several incomparable minima. -/
theorem global_tuple (S : Shape P) (U : Group)
    (a : ∀ p, ((panel S U).obj p).carrier)
    (ok : ∀ p q (h : S.le p q), ((panel S U).map h).send (a p) = a q) :
    ∃ b : (product U P).carrier, (∀ p, (restrict S U p).send b = a p) ∧
      ∀ c, (∀ p, (restrict S U p).send c = a p) → c = b := by
  let b : P → U.carrier := fun p => a p ⟨p,S.refl p⟩
  refine ⟨b,?_,?_⟩
  · intro p
    funext i
    exact congrArg (fun f : Upper S i.val → U.carrier => f ⟨i.val,S.refl i.val⟩)
      (ok p i.val i.property).symm
  · intro c all
    funext p
    exact congrArg (fun f : Upper S p → U.carrier => f ⟨p,S.refl p⟩) (all p)

/-- No compatibility between the chosen objectwise embeddings is assumed. -/
structure Copies (D : Diagram S) (U : Group) where
  j : ∀ p, Hom (D.obj p) U
  mono : ∀ p, Faithful (j p)

namespace Copies
variable (C : Copies D U)

def embed (p : P) : Hom (D.obj p) ((panel S U).obj p) where
  send := fun x i => (C.j i.val).send ((D.map i.property).send x)
  unit := by
    funext i
    exact ((congrArg (C.j i.val).send (D.map i.property).unit).trans (C.j i.val).unit)
  mul := by
    intro x y
    funext i
    exact ((congrArg (C.j i.val).send ((D.map i.property).mul x y)).trans
      ((C.j i.val).mul _ _))

theorem identity (p : P) : (C.embed p).send (D.obj p).e = ((panel S U).obj p).e :=
  (C.embed p).unit

theorem multiply (p : P) (x y : (D.obj p).carrier) :
    (C.embed p).send ((D.obj p).mul x y) =
      ((panel S U).obj p).mul ((C.embed p).send x) ((C.embed p).send y) :=
  (C.embed p).mul x y

theorem natural (h : S.le p q) (x : (D.obj p).carrier) :
    ((panel S U).map h).send ((C.embed p).send x) =
      (C.embed q).send ((D.map h).send x) := by
  funext i
  exact congrArg (C.j i.val).send (D.comp h i.property x).symm

theorem injective (p : P) : Faithful (C.embed p) := by
  intro x y h
  have e := congrArg (fun f : Upper S p → U.carrier => f ⟨p,S.refl p⟩) h
  have t : (D.map (S.refl p)).send x = (D.map (S.refl p)).send y := C.mono p _ _ e
  simpa only [D.ident] using t

theorem power_iff (p : P) (x : (D.obj p).carrier) (k : Nat) :
    ((panel S U).obj p).pow ((C.embed p).send x) k = ((panel S U).obj p).e ↔
      (D.obj p).pow x k = (D.obj p).e :=
  (C.embed p).power_iff (C.injective p) x k

theorem order_iff (p : P) (x : (D.obj p).carrier) (m : Nat) :
    ((panel S U).obj p).Order ((C.embed p).send x) m ↔ (D.obj p).Order x m :=
  (C.embed p).order_iff (C.injective p) x m

abbrev Values (D : Diagram S) (X : Type) := ∀ p, X → (D.obj p).carrier

def Compatible (a : Values D X) :=
  ∀ {p q} (h : S.le p q) x, (D.map h).send (a p x) = a q x

/-- A single base assignment, even if P has no least object. -/
def base (a : Values D X) (x : X) : (product U P).carrier :=
  fun q => (C.j q).send (a q x)

def atPanel (a : Values D X) (p : P) (x : X) :=
  (restrict S U p).send (C.base a x)

theorem base_natural (a : Values D X) (h : S.le p q) (x : X) :
    ((panel S U).map h).send (C.atPanel a p x) = C.atPanel a q x := rfl

/-- Independent choices at all coordinates. Evaluation of every signed
    word after restriction agrees with the original choice at that
    coordinate. No compatibility is needed for this statement. -/
theorem word_coordinate (a : Values D X) (p : P) (i : Upper S p)
    (w : List (X × Bool)) :
    (evaluation U i).send (((panel S U).obj p).word (C.atPanel a p) w) =
      (C.j i.val).send ((D.obj i.val).word (a i.val) w) := by
  exact ((evaluation U i).word (C.atPanel a p) w).trans
    ((C.j i.val).word (a i.val) w).symm

theorem all_future (a : Values D X) (p : P) (w : List (X × Bool)) (k : Nat) :
    let B := (panel S U).obj p
    B.pow (B.word (C.atPanel a p) w) k = B.e ↔
      ∀ q, S.le p q → (D.obj q).pow ((D.obj q).word (a q) w) k = (D.obj q).e := by
  let B := (panel S U).obj p
  let y := B.pow (B.word (C.atPanel a p) w) k
  have coord (i : Upper S p) : (evaluation U i).send y = U.e ↔
      (D.obj i.val).pow ((D.obj i.val).word (a i.val) w) k = (D.obj i.val).e := by
    change (evaluation U i).send ((product U (Upper S p)).pow
      (B.word (C.atPanel a p) w) k) = U.e ↔ _
    rw [Hom.pow,C.word_coordinate]
    exact (C.j i.val).power_iff (C.mono i.val) _ _
  constructor
  · intro h q hq
    apply (coord ⟨q,hq⟩).mp
    exact congrArg (evaluation U (⟨q,hq⟩ : Upper S p)).send h
  · intro all
    funext i
    exact (coord i).mpr (all i.val i.property)

theorem base_agrees {a : Values D X} (ok : Compatible a) (p : P) (x : X) :
    C.atPanel a p x = (C.embed p).send (a p x) := by
  funext i
  exact congrArg (C.j i.val).send (ok i.property x).symm

theorem word_agrees {a : Values D X} (ok : Compatible a) (p : P) (w : List (X × Bool)) :
    ((panel S U).obj p).word (C.atPanel a p) w =
      (C.embed p).send ((D.obj p).word (a p) w) := by
  rw [Hom.word]
  exact congrArg (fun v => ((panel S U).obj p).word v w)
    (funext (C.base_agrees ok p))

include C in
theorem common_assignment {a : Values D X} (ok : Compatible a) :
    ∃ b : X → (product U P).carrier, ∀ p w m,
      ((panel S U).obj p).Order
        (((panel S U).obj p).word (fun x => (restrict S U p).send (b x)) w) m ↔
      (D.obj p).Order ((D.obj p).word (a p) w) m := by
  refine ⟨C.base a,?_⟩
  intro p w m
  change ((panel S U).obj p).Order (((panel S U).obj p).word (C.atPanel a p) w) m ↔ _
  rw [C.word_agrees ok,C.order_iff]

end Copies

/-! For an explicitly enumerated index, construct words of the product
    by concatenating a local word for each coordinate. -/

variable {A : Type} [DecidableEq P]

def single (U : Group) (gen : A → U.carrier) (a : P × A) :
    (product U P).carrier := fun i => if i = a.1 then gen a.2 else U.e

def tag (p : P) (w : List (A × Bool)) : List ((P × A) × Bool) :=
  w.map (fun a => ((p,a.1),a.2))

theorem inv_unit (U : Group) : U.inv U.e = U.e := by
  simpa only [U.left] using U.rinv U.e

theorem tagged (U : Group) (gen : A → U.carrier) (p q : P) (w : List (A × Bool)) :
    (evaluation U q).send ((product U P).word (single U gen) (tag p w)) =
      if q = p then U.word gen w else U.e := by
  rw [Hom.word]
  induction w with
  | nil => simp [tag,Group.word]
  | cons a w ih =>
    obtain ⟨x,neg⟩ := a
    change U.word _ (((p,x),neg)::tag p w) = _
    rw [Group.word,ih]
    by_cases e : q = p
    · simp [evaluation,single,e,Group.word]
    · cases neg <;> simp [evaluation,single,e,Group.word,inv_unit,U.left]

def concatenate (ps : List P) (words : P → List (A × Bool)) :=
  ps.bind (fun p => tag p (words p))

theorem concatenated (U : Group) (gen : A → U.carrier) {ps : List P}
    (nd : ps.Nodup) (words : P → List (A × Bool)) (q : P) :
    (evaluation U q).send ((product U P).word (single U gen) (concatenate ps words)) =
      if q ∈ ps then U.word gen (words q) else U.e := by
  induction ps with
  | nil => simp [concatenate,Group.word,Hom.unit]
  | cons p ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have e : concatenate (p::ps) words = tag p (words p) ++ concatenate ps words :=
      List.bind_cons _ _ _
    rw [e,word_append,Hom.mul,tagged,ih tail]
    by_cases eq : q = p
    · subst p
      simp [fresh,U.right]
    · simp [eq,U.left]

theorem product_word (U : Group) (gen : A → U.carrier) {ps : List P}
    (nd : ps.Nodup) (full : ∀ p, p ∈ ps)
    (onto : ∀ x, ∃ w, U.word gen w = x) (b : (product U P).carrier) :
    ∃ w, (product U P).word (single U gen) w = b := by
  obtain ⟨words,hw⟩ := Classical.skolem.mp (fun p => onto (b p))
  refine ⟨concatenate ps words,?_⟩
  funext q
  exact (concatenated U gen nd words q).trans ((if_pos (full q)).trans (hw q))

/-- One fixed tagged alphabet. Encode each original letter only once.
    At every setting, arbitrary signed words on those encoded letters
    have exactly the prescribed orders, including infinite order. -/
theorem common_words (C : Copies D U) (gen : A → U.carrier) {ps : List P}
    (nd : ps.Nodup) (full : ∀ p, p ∈ ps) (onto : ∀ x, ∃ w, U.word gen w = x)
    {a : Copies.Values D X} (ok : Copies.Compatible a) :
    ∃ encode : X → List ((P × A) × Bool), ∀ p,
      let B := (panel S U).obj p
      let localGen := fun y => (restrict S U p).send (single U gen y)
      let values := fun x => B.word localGen (encode x)
      (∀ x, values x = (C.embed p).send (a p x)) ∧
      ∀ w m, B.Order (B.word values w) m ↔ (D.obj p).Order ((D.obj p).word (a p) w) m := by
  obtain ⟨encode,works⟩ := Classical.skolem.mp
    (fun x => product_word U gen nd full onto (C.base a x))
  refine ⟨encode,?_⟩
  intro p
  let B := (panel S U).obj p
  let localGen := fun y => (restrict S U p).send (single U gen y)
  have eq : (fun x => B.word localGen (encode x)) = C.atPanel a p := by
    funext x
    exact ((restrict S U p).word (single U gen) (encode x)).symm.trans
      (congrArg (restrict S U p).send (works x))
  constructor
  · intro x
    exact (congrFun eq x).trans (C.base_agrees ok p x)
  · intro w m
    change B.Order (B.word (fun x => B.word localGen (encode x)) w) m ↔ _
    rw [eq]
    exact (congrArg (fun y => B.Order y m) (C.word_agrees ok p w)).to_iff.trans
      (C.order_iff p _ _)

end UniversalPanel
