/-!
Prepend proofs/ThreePass.lean. This is the integer-indexed complex.
All paths use the three specified vertex classes and actual edges.
Fillings are finite chains of elementary edge-path moves. The comparison
with continuous nullhomotopy, construction of covering transformations
and geometric conclusions are outside this file.
-/

namespace TriangleWords
open ThreePass ThreePass.Group

variable {G : Type} [Group G]

theorem inv_only {x y : G} (h : x*y = 1) : y = inv x :=
  cancel_left (h.trans (rinv x).symm)

theorem inv_one : inv (1 : G) = 1 := by simpa only [left] using rinv (1 : G)

theorem inv_inv (x : G) : inv (inv x) = x := (inv_only (linv x)).symm

theorem inv_product (x y : G) : inv (x*y) = inv y * inv x := by
  symm
  apply inv_only
  rw [← assoc,assoc x y,rinv,right,rinv]

def pow (x : G) : Int → G
  | .ofNat n => power x n
  | .negSucc n => inv (power x (n+1))

theorem pow_zero (x : G) : pow x 0 = 1 := rfl
theorem pow_one (x : G) : pow x 1 = x := left x

theorem pow_neg_nat (x : G) (n : Nat) : pow x (- (n : Int)) = inv (power x n) := by
  cases n with
  | zero => exact inv_one.symm
  | succ n => rw [Int.neg_ofNat_succ]; rfl

theorem power_front (x : G) (n : Nat) : power x (n+1) = x * power x n :=
  commute_power (x := x) (y := x) rfl n

theorem pow_next (x : G) (i : Int) : pow x (i+1) = pow x i * x := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    rw [Int.negSucc_eq, show -((n : Int)+1)+1 = - (n : Int) by omega,
      pow_neg_nat,show -((n : Int)+1) = - ((n+1 : Nat) : Int) by omega,
      pow_neg_nat,power_front x n,inv_product,assoc,linv,right]

theorem pow_add_nat (x : G) (i : Int) (n : Nat) :
    pow x (i+n) = pow x i * power x n := by
  induction n with
  | zero => simp [power,right]
  | succ n ih =>
    rw [show i + (n.succ : Int) = (i+n)+1 by omega,pow_next,ih,power,assoc]

theorem pow_add (x : G) (i j : Int) : pow x (i+j) = pow x i * pow x j := by
  cases j with
  | ofNat n => exact pow_add_nat x i n
  | negSucc n =>
    rw [Int.negSucc_coe,pow_neg_nat]
    apply cancel_right (z := power x (n+1))
    rw [← pow_add_nat,show i + -((n+1 : Nat) : Int) + (n+1 : Nat) = i by omega,
      assoc,linv,right]

theorem pow_neg (x : G) (i : Int) : pow x (-i) = inv (pow x i) := by
  apply inv_only
  rw [← pow_add,show i + -i = 0 by omega,pow_zero]

theorem pow_inv (x : G) (i : Int) : pow (inv x) i = pow x (-i) := by
  have nat (n : Nat) : power (inv x) n = inv (power x n) := by
    induction n with
    | zero => exact inv_one.symm
    | succ n ih =>
      change power (inv x) n * inv x = _
      rw [ih,power_front x,inv_product]
  cases i with
  | ofNat n => rw [Int.ofNat_eq_coe,pow_neg_nat]; exact nat n
  | negSucc n =>
    rw [Int.negSucc_coe,pow_neg_nat,nat,inv_inv,show - -((n+1 : Nat) : Int) = ((n+1 : Nat) : Int) by omega]
    rfl

structure Bases (G : Type) where
  x : G
  y : G
  z : G

def F (g : Bases G) (t : Int) := pow g.x t * pow g.y t * pow g.z t
def D (g : Bases G) (t : Int) := pow g.x t * pow g.y t * pow (g.x*g.y) (-t)
def Hits (g : Bases G) (S : Int → Prop) := ∀ t, S t → F g t = 1

theorem defect (g : Bases G) (one : F g 1 = 1) (t : Int) : F g t = D g t := by
  simp only [F,pow_one] at one
  rw [F,inv_only one,pow_inv]
  rfl

theorem defect_iff (g : Bases G) (t : Int) :
    D g t = 1 ↔ pow g.x t * pow g.y t = pow (g.x*g.y) t := by
  rw [D,pow_neg]
  constructor
  · intro h
    exact cancel_right (h.trans (rinv _).symm)
  · intro h
    rw [h,rinv]

inductive Vertex where
  | A (i : Int)
  | B (j : Int)
  | C (k : Int)

open Vertex

inductive Edge : Vertex → Vertex → Type where
  | ab (i j : Int) : Edge (A i) (B j)
  | bc (j k : Int) : Edge (B j) (C k)
  | ca (k i : Int) : Edge (C k) (A i)
  | ba (j i : Int) : Edge (B j) (A i)
  | cb (k j : Int) : Edge (C k) (B j)
  | ac (i k : Int) : Edge (A i) (C k)

open Edge
variable {p q r s : Vertex} {S : Int → Prop}

def rev : Edge p q → Edge q p
  | ab i j => ba j i
  | bc j k => cb k j
  | ca k i => ac i k
  | ba j i => ab i j
  | cb k j => bc j k
  | ac i k => ca k i

def label (g : Bases G) : Edge p q → G
  | ab i j => pow g.x (i+j) * pow g.y i
  | bc j k => pow g.y (j+k) * pow g.z j
  | ca k i => pow g.z (k+i) * pow g.x k
  | ba j i => inv (pow g.x (i+j) * pow g.y i)
  | cb k j => inv (pow g.y (j+k) * pow g.z j)
  | ac i k => inv (pow g.z (k+i) * pow g.x k)

theorem label_rev (g : Bases G) (e : Edge p q) : label g (rev e) = inv (label g e) := by
  cases e <;> simp only [label,rev,inv_inv]

inductive Walk : Vertex → Vertex → Type where
  | nil {p} : Walk p p
  | step {p q r} (e : Edge p q) (tail : Walk q r) : Walk p r

open Walk

def product {p q : Vertex} (g : Bases G) : Walk p q → G
  | nil => 1
  | step e w => label g e * product g w

def join {p q r : Vertex} : Walk p q → Walk q r → Walk p r
  | nil, v => v
  | step e w, v => step e (join w v)

theorem product_join (g : Bases G) (u : Walk p q) (v : Walk q r) :
    product g (join u v) = product g u * product g v := by
  induction u with
  | nil => simp [join,product,left]
  | step e u ih => rw [join,product,ih,product,assoc]

def reverse {p q : Vertex} : Walk p q → Walk q p
  | nil => nil
  | step e t => join (reverse t) (step (rev e) nil)

theorem product_reverse (g : Bases G) (u : Walk p q) :
    product g (reverse u) = inv (product g u) := by
  induction u with
  | nil => exact inv_one.symm
  | step e u ih => rw [reverse,product_join,ih,product,product,right,label_rev,product,inv_product]

def triangle (i j k : Int) : Walk (A i) (A i) :=
  step (ab i j) (step (bc j k) (step (ca k i) nil))

theorem triangle_label (g : Bases G) (i j k : Int) :
    product g (triangle i j k) = pow g.x (-k) * F g (i+j+k) * pow g.x k := by
  have z : pow g.z j * pow g.z (k+i) = pow g.z (i+j+k) := by
    rw [← pow_add,show j+(k+i) = i+j+k by omega]
  have y : pow g.y i * pow g.y (j+k) = pow g.y (i+j+k) := by
    rw [← pow_add,show i+(j+k) = i+j+k by omega]
  have x : pow g.x (-k) * pow g.x (i+j+k) = pow g.x (i+j) := by
    rw [← pow_add,show -k+(i+j+k) = i+j by omega]
  simp only [triangle,product,label,right,F,assoc]
  rw [← assoc (pow g.y i) (pow g.y (j+k)),y,
    ← assoc (pow g.z j) (pow g.z (k+i)),z,
    ← assoc (pow g.x (-k)) (pow g.x (i+j+k)),x]

theorem triangle_iff (g : Bases G) (i j k : Int) :
    product g (triangle i j k) = 1 ↔ F g (i+j+k) = 1 := by
  rw [triangle_label,pow_neg]
  constructor
  · intro h
    apply cancel_left (z := inv (pow g.x k))
    apply cancel_right (z := pow g.x k)
    rw [h,right,linv]
  · intro h
    rw [h,right,linv]

/-- A face may be traversed starting at any corner in either direction. -/
inductive Face (S : Int → Prop) :
    {p q r : Vertex} → Edge p q → Edge q r → Edge r p → Prop
  | forward (i j k : Int) : S (i+j+k) → Face S (ab i j) (bc j k) (ca k i)
  | rotate {p q r} {a : Edge p q} {b : Edge q r} {c : Edge r p} :
      Face S a b c → Face S b c a
  | backward {p q r} {a : Edge p q} {b : Edge q r} {c : Edge r p} :
      Face S a b c → Face S (rev c) (rev b) (rev a)

variable {g : Bases G} {a : Edge p q} {b : Edge q r} {c : Edge r p}

theorem face_product (hits : Hits g S) (f : Face S a b c) :
    label g a * label g b * label g c = 1 := by
  induction f with
  | forward i j k h =>
    have closed := (triangle_iff g i j k).mpr (hits _ h)
    simpa only [triangle,product,right,assoc] using closed
  | @rotate p q r a b c _ ih =>
    apply cancel_left (z := label g a)
    rw [← assoc,← assoc,ih,left,right]
  | @backward p q r a b c _ ih =>
    rw [label_rev,label_rev,label_rev,← inv_product,← inv_product,← assoc,ih,inv_one]

theorem shortcut (hits : Hits g S) (f : Face S a b c) :
    label g a * label g b = label g (rev c) := by
  rw [label_rev]
  exact cancel_right ((face_product hits f).trans (linv _).symm)

/-- Elementary homotopy at fixed endpoints. The tail in the two
    elementary moves and the prefix rule put them anywhere in a path. -/
inductive Deform (S : Int → Prop) :
    {p q : Vertex} → Walk p q → Walk p q → Prop
  | refl {p q} (u : Walk p q) : Deform S u u
  | symm {p q} {u v : Walk p q} : Deform S u v → Deform S v u
  | trans {p q} {u v w : Walk p q} : Deform S u v → Deform S v w → Deform S u w
  | front {p q r} (e : Edge p q) {u v : Walk q r} :
      Deform S u v → Deform S (step e u) (step e v)
  | spur {p q r} (e : Edge p q) (u : Walk p r) : Deform S (step e (step (rev e) u)) u
  | face {p q r s} {a : Edge p q} {b : Edge q r} {c : Edge r p} :
      Face S a b c → (u : Walk r s) → Deform S (step a (step b u)) (step (rev c) u)

theorem invariant (hits : Hits g S) {u v : Walk p q} (h : Deform S u v) :
    product g u = product g v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik
  | front e _ ih => rw [product,product,ih]
  | spur e u => rw [product,product,label_rev,← assoc,rinv,left]
  | face f u => rw [product,product,product,← assoc,shortcut hits f]

theorem rev_rev (a : Edge p q) : rev (rev a) = a := by cases a <;> rfl

theorem face_contracts (f : Face S a b c) :
    Deform S (step a (step b (step c nil))) nil := by
  apply Deform.trans (Deform.face f (step c nil))
  simpa only [rev_rev] using Deform.spur (S := S) (rev c) nil

theorem given_contracts (i j k : Int) (h : S (i+j+k)) :
    Deform S (triangle i j k) nil :=
  face_contracts (Face.forward i j k h)

theorem filling_forces (hits : Hits g S) {i j k : Int}
    (fill : Deform S (triangle i j k) nil) : F g (i+j+k) = 1 :=
  (triangle_iff g i j k).mp (invariant hits fill)

theorem at_C (hits : Hits g S) (t : Int)
    (fill : Deform S (triangle 0 0 t) nil) : F g t = 1 := by
  simpa using filling_forces hits fill

theorem at_B (g : Bases G) (t : Int) :
    product g (triangle 0 t 0) = F g t := by
  simp [triangle_label,pow_zero,left,right]

theorem missing_word (hits : Hits g S) (one : S 1) (t : Int) :
    product g (triangle 0 t 0) = D g t :=
  (at_B g t).trans (defect g (hits 1 one) t)

theorem filling_power (hits : Hits g S) (one : S 1) (t : Int)
    (fill : Deform S (triangle 0 t 0) nil) :
    pow g.x t * pow g.y t = pow (g.x*g.y) t := by
  apply (defect_iff _ _).mp
  exact (missing_word hits one t).symm.trans (invariant hits fill)

/-! The word path used in the faithfulness argument. A step appends
    the indicated power on the right. Each position records all three
    index translations of the current prefix. -/

structure Position where
  i : Int
  j : Int
  k : Int
  balanced : i+j+k = 0

def origin : Position := ⟨0,0,0,rfl⟩

inductive Letter where
  | X (t : Int)
  | Y (t : Int)
  | Z (t : Int)

open Letter

def value (g : Bases G) : Letter → G
  | X t => pow g.x t
  | Y t => pow g.y t
  | Z t => pow g.z t

def advance (p : Position) : Letter → Position
  | X t => ⟨p.i,p.j+t,p.k-t,by have h := p.balanced; omega⟩
  | Y t => ⟨p.i-t,p.j,p.k+t,by have h := p.balanced; omega⟩
  | Z t => ⟨p.i+t,p.j-t,p.k,by have h := p.balanced; omega⟩

def segment (p : Position) : (l : Letter) → Walk (A p.i) (A (advance p l).i)
  | X _ => nil
  | Y t => step (ab p.i p.j) (step (ba p.j (p.i-t)) nil)
  | Z t => step (ac p.i p.k) (step (ca p.k (p.i+t)) nil)

theorem x_step (g : Bases G) (p : Position) (t : Int) :
    product g (segment p (X t)) = pow g.x (-p.k) * pow g.x t * pow g.x (p.k-t) := by
  rw [← pow_add,← pow_add,show -p.k+t+(p.k-t)=0 by omega,pow_zero]
  rfl

theorem y_step (g : Bases G) (p : Position) (t : Int) :
    product g (segment p (Y t)) = pow g.x (-p.k) * pow g.y t * pow g.x (p.k+t) := by
  have h := p.balanced
  simp only [segment,product,label,right,inv_product]
  rw [← pow_neg,← pow_neg,show p.i+p.j = -p.k by omega,
    show -(p.i-t+p.j) = p.k+t by omega,← assoc,assoc (pow g.x (-p.k)),
    ← pow_add,show p.i + -(p.i-t) = t by omega]

theorem z_step (g : Bases G) (p : Position) (t : Int) :
    product g (segment p (Z t)) = pow g.x (-p.k) * pow g.z t * pow g.x p.k := by
  simp only [segment,product,label,right,inv_product]
  rw [← pow_neg,← pow_neg,← assoc,assoc (pow g.x (-p.k)),
    ← pow_add,show -(p.k+p.i)+(p.k+(p.i+t)) = t by omega]

theorem segment_label (g : Bases G) (p : Position) (l : Letter) :
    product g (segment p l) =
      pow g.x (-p.k) * value g l * pow g.x (advance p l).k := by
  cases l with
  | X t => exact x_step g p t
  | Y t => exact y_step g p t
  | Z t => exact z_step g p t

def finish (p : Position) : List Letter → Position
  | [] => p
  | l::w => finish (advance p l) w

def project (p : Position) : (w : List Letter) → Walk (A p.i) (A (finish p w).i)
  | [] => nil
  | l::w => join (segment p l) (project (advance p l) w)

def word (g : Bases G) : List Letter → G
  | [] => 1
  | l::w => value g l * word g w

theorem telescope (g : Bases G) (p : Position) (w : List Letter) :
    product g (project p w) = pow g.x (-p.k) * word g w * pow g.x (finish p w).k := by
  induction w generalizing p with
  | nil => simp [project,finish,product,word,pow_neg,right,linv]
  | cons l w ih =>
    rw [project,product_join,segment_label,ih,word,finish,pow_neg g.x (advance p l).k]
    simp only [assoc]
    rw [← assoc (pow g.x (advance p l).k) (inv _),rinv,left]

/-- Index-zero translation is stronger than just closing the A vertex. -/
theorem closed_word (g : Bases G) {w : List Letter} (zero : finish origin w = origin) :
    product g (project origin w) = word g w := by
  rw [telescope,zero]
  simp [origin,pow_zero,left,right]

inductive Null (S : Int → Prop) : {u v : Vertex} → Walk u v → Prop
  | fill {u} {w : Walk u u} : Deform S w nil → Null S w

theorem null_label (hits : Hits g S) {w : Walk p q} (h : Null S w) : product g w = 1 := by
  cases h with
  | fill f => exact invariant hits f

theorem word_forced (hits : Hits g S) {w : List Letter} (zero : finish origin w = origin)
    (filled : Null S (project origin w)) : word g w = 1 :=
  (closed_word g zero).symm.trans (null_label hits filled)

/-- The projected three-letter query runs from A0 via Bt and A(-t)
    to C0. Its middle detour lies in the zero face. -/
def query (t : Int) := [X t,Y t,Z t]

theorem query_word (g : Bases G) (t : Int) : word g (query t) = F g t := by
  simp [word,query,value,F,right,assoc]

theorem query_zero (t : Int) : finish origin (query t) = origin := by
  simp [finish,origin,advance,query] <;> omega

def detour (t : Int) : Walk (A 0) (A 0) :=
  step (ab 0 t) (step (ba t (-t)) (step (ac (-t) 0) (step (ca 0 0) nil)))

theorem detour_shortens (zero : S 0) (t : Int) :
    Deform S (detour t) (triangle 0 t 0) := by
  have h := Face.forward (-t) t 0 (S := S) (by rw [show -t+t+0 = 0 by omega]; exact zero)
  have turn : Face S (ba t (-t)) (ac (-t) 0) (cb 0 t) := h.backward.rotate.rotate
  exact Deform.front _ (Deform.face turn (step (ca 0 0) nil))

theorem query_path (t : Int) : HEq (project origin (query t)) (detour t) := by
  have path (b a c d : Int) (hb : b = t) (ha : a = -t) (hc : c = 0) (hd : d = 0) :
      HEq (step (ab 0 b) (step (ba b a) (step (ac a c) (step (ca c d) nil)))) (detour t) := by
    subst b a c d
    rfl
  exact path (0+t) (0-t) (0-t+t) (0-t+t) (by omega) (by omega) (by omega) (by omega)

def edges {p q : Vertex} : Walk p q → Nat
  | nil => 0
  | step _ w => edges w + 1

theorem join_edges (u : Walk p q) (v : Walk q r) :
    edges (join u v) = edges u + edges v := by
  induction u with
  | nil => simp [join,edges]
  | step e u ih =>
    rw [join,edges,ih,edges]
    omega

theorem project_bound (p : Position) (w : List Letter) :
    edges (project p w) ≤ 2*w.length := by
  induction w generalizing p with
  | nil => simp [project,edges]
  | cons l w ih =>
    have b : edges (segment p l) ≤ 2 := by cases l <;> simp [segment,edges]
    have h := ih (advance p l)
    rw [project,join_edges,List.length_cons]
    omega

/-! The X-translation identifies the two boundary conventions in
    three_scans.md and free_powers.md even before taking labels. -/
def shift (t : Int) : Vertex → Vertex
  | A i => A i
  | B j => B (j+t)
  | C k => C (k-t)

def shiftEdge {p q : Vertex} (t : Int) : Edge p q → Edge (shift t p) (shift t q)
  | ab i j => ab i (j+t)
  | ba j i => ba (j+t) i
  | bc j k => bc (j+t) (k-t)
  | cb k j => cb (k-t) (j+t)
  | ca k i => ca (k-t) i
  | ac i k => ac i (k-t)

theorem shift_rev (t : Int) (e : Edge p q) :
    shiftEdge t (rev e) = rev (shiftEdge t e) := by
  cases e <;> rfl

theorem shift_face (t : Int) (f : Face S a b c) :
    Face S (shiftEdge t a) (shiftEdge t b) (shiftEdge t c) := by
  induction f with
  | forward i j k h =>
    exact Face.forward i (j+t) (k-t)
      (by rw [show i+(j+t)+(k-t) = i+j+k by omega]; exact h)
  | rotate _ ih => exact ih.rotate
  | backward _ ih =>
    rw [shift_rev,shift_rev,shift_rev]
    exact ih.backward

def shiftWalk {p q : Vertex} (t : Int) : Walk p q → Walk (shift t p) (shift t q)
  | nil => nil
  | step e w => step (shiftEdge t e) (shiftWalk t w)

theorem shift_moves (t : Int) {u v : Walk p q} (h : Deform S u v) :
    Deform S (shiftWalk t u) (shiftWalk t v) := by
  induction h with
  | refl => exact Deform.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | front e _ ih => exact Deform.front (shiftEdge t e) ih
  | spur e u =>
    rw [shiftWalk,shiftWalk,shift_rev]
    exact Deform.spur _ _
  | face f u =>
    rw [shiftWalk,shiftWalk,shiftWalk,shift_rev]
    exact Deform.face (shift_face t f) _

theorem shift_filling (t : Int) {i j k : Int} (f : Deform S (triangle i j k) nil) :
    Deform S (triangle i (j+t) (k-t)) nil := shift_moves t f

theorem same_filling (t : Int) :
    Deform S (triangle 0 0 t) nil ↔ Deform S (triangle 0 t 0) nil := by
  constructor
  · intro f
    have h := shift_filling t f
    rw [show (0:Int)+t = t by omega,show t-t=0 by omega] at h
    exact h
  · intro f
    have h := shift_filling (-t) f
    rw [show t + -t = 0 by omega,show (0:Int) - -t = t by omega] at h
    exact h

def retarget {p q r : Vertex} (u : Walk p q) (h : q = r) : Walk p r := h ▸ u

theorem retarget_heq (u : Walk p q) (h : q = r) : HEq (retarget u h) u := by
  cases h
  rfl

def queryLoop (t : Int) : Walk (A 0) (A 0) :=
  retarget (project origin (query t)) (congrArg (fun p => A p.i) (query_zero t))

theorem queryLoop_eq (t : Int) : queryLoop t = detour t := by
  unfold queryLoop
  apply eq_of_heq
  exact (retarget_heq _ _).trans (query_path t)

/-- Without any group assumptions the three-letter projected query
    contracts by elementary moves exactly when the queried triangle
    in the other corner convention contracts. -/
theorem query_filling_iff (zero : S 0) (t : Int) :
    Deform S (queryLoop t) nil ↔ Deform S (triangle 0 0 t) nil := by
  rw [queryLoop_eq,same_filling]
  have h := detour_shortens zero t
  exact ⟨fun f => h.symm.trans f,fun f => h.trans f⟩

/-! Local combinatorics for the Sidon condition. The link of a vertex
    with index i has one side for each other vertex class. -/
structure Ray where
  side : Bool
  index : Int

def Link (S : Int → Prop) (i : Int) (a b : Ray) :=
  a.side ≠ b.side ∧ S (i+a.index+b.index)

def Separated (S : Int → Prop) (i : Int) (a b : Ray) :=
  a ≠ b ∧ ¬Link S i a b ∧ ¬∃ c, Link S i a c ∧ Link S i c b

def Sidon (P : Int → Prop) :=
  ∀ a b c d, P a → P b → P c → P d → a ≠ b → a-b = c-d → a = c ∧ b = d

theorem side_of_common {a b c : Ray} {i : Int} (u : Link S i a c) (v : Link S i c b) :
    a.side = b.side := by
  have x := u.1
  have y := v.1
  cases h₁ : a.side <;> cases h₂ : b.side <;> cases h₃ : c.side <;>
    simp [h₁,h₂,h₃] at x y ⊢

theorem ray_ext {a b : Ray} (side : a.side = b.side) (index : a.index = b.index) :
    a = b := by
  cases a
  cases b
  simp only [Ray.mk.injEq]
  exact ⟨side,index⟩

theorem no_square (h : Sidon S) {a b c d : Ray} {i : Int} (ne : a ≠ b)
    (ac : Link S i a c) (cb : Link S i c b) (ad : Link S i a d) (db : Link S i d b) :
    c = d := by
  have idx : a.index ≠ b.index := fun eq => ne (ray_ext (side_of_common ac cb) eq)
  have first := (h _ _ _ _ ac.2 cb.2 ad.2 db.2 (by omega) (by omega)).1
  apply ray_ext
  · exact side_of_common (a := c) (b := d) (c := a) (S := S) (i := i)
      ⟨Ne.symm ac.1,by rw [show i+c.index+a.index = i+a.index+c.index by omega]; exact ac.2⟩ ad
  · omega

/-- Two distinct directions to the other two corners of an omitted
    face have neither a link edge nor a two-step path. -/
theorem missing_corner {i : Int} {a b : Ray} (sides : a.side ≠ b.side)
    (missing : ¬ S (i+a.index+b.index)) : Separated S i a b := by
  refine ⟨fun eq => sides (congrArg Ray.side eq),fun h => missing h.2,?_⟩
  rintro ⟨c,u,v⟩
  exact sides (side_of_common u v)

/-- At A0 or C0 two different missed B indices cannot share a neighbor. -/
theorem missed_turn {P : Int → Prop} (h : Sidon P) (sub : ∀ t, S t → P t)
    {a b : Ray} (same : a.side = b.side) (diff : a.index ≠ b.index)
    (pa : P a.index) (pb : P b.index) (absent : ¬ S a.index) :
    Separated S 0 a b := by
  refine ⟨fun eq => diff (congrArg Ray.index eq),fun l => l.1 same,?_⟩
  rintro ⟨c,u,v⟩
  have eq := (h _ _ _ _ pa pb (sub _ u.2) (sub _ v.2) diff (by omega)).1
  exact absent (eq.symm ▸ u.2)

/-! Two ways to apply the algebra. The first concatenates signed
    missed loops. No nontriviality or freeness assumption is used.
    The second makes the hypothesis needed from the lifts explicit. -/

def circuit (entry : Int × Bool) : Walk (A 0) (A 0) :=
  if entry.2 then reverse (triangle 0 entry.1 0) else triangle 0 entry.1 0

def circuits : List (Int × Bool) → Walk (A 0) (A 0)
  | [] => nil
  | entry::l => join (circuit entry) (circuits l)

def defects (g : Bases G) : List (Int × Bool) → G
  | [] => 1
  | (t,neg)::l => (if neg then inv (D g t) else D g t) * defects g l

theorem defects_label (hits : Hits g S) (one : S 1) (l : List (Int × Bool)) :
    product g (circuits l) = defects g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨t,neg⟩ := a
    cases neg <;> simp [circuits,circuit,product_join,product_reverse,
      missing_word hits one,ih,defects]

theorem defects_forced (hits : Hits g S) (one : S 1) {l : List (Int × Bool)}
    (h : Deform S (circuits l) nil) : defects g l = 1 :=
  (defects_label hits one l).symm.trans (invariant hits h)

def negate : Letter → Letter
  | X t => X (-t)
  | Y t => Y (-t)
  | Z t => Z (-t)

theorem word_join (g : Bases G) (u v : List Letter) :
    word g (u++v) = word g u * word g v := by
  induction u with
  | nil => simp [word,left]
  | cons a u ih =>
    change value g a * word g (u++v) = value g a * word g u * word g v
    rw [ih,assoc]

theorem word_inverse (g : Bases G) (u : List Letter) :
    word g (u.reverse.map negate) = inv (word g u) := by
  induction u with
  | nil => exact inv_one.symm
  | cons a u ih =>
    rw [List.reverse_cons,List.map_append,word_join,ih]
    cases a <;> simp [word,negate,value,pow_neg,right,inv_product]

theorem compare_words (g : Bases G) (u v : List Letter) :
    word g (u ++ v.reverse.map negate) = 1 ↔ word g u = word g v := by
  rw [word_join,word_inverse]
  exact ⟨fun h => cancel_right (h.trans (rinv _).symm),fun h => by rw [h,rinv]⟩

/-- A kernel certificate for an external model (e.g. the three lifts).
    The condition on words of value one is a hypothesis, not a proof
    about continuous motions or covering spaces. -/
def KernelCertificate (S : Int → Prop) (g : Bases G) :=
  ∀ w, word g w = 1 → finish origin w = origin ∧ Null S (project origin w)

theorem equality_transfer {H : Type} [Group H] {model : Bases H}
    (kernel : KernelCertificate S model) (hits : Hits g S) (u v : List Letter)
    (eq : word model u = word model v) : word g u = word g v := by
  obtain ⟨closed,filled⟩ := kernel _ ((compare_words model u v).mpr eq)
  exact (compare_words g u v).mp (word_forced hits closed filled)

/-- If a model satisfies both hypotheses it detects exactly the
    equalities common to all group interpretations of the relations. -/
theorem universal_equality (kernel : KernelCertificate S g) (hits : Hits g S)
    (u v : List Letter) :
    word g u = word g v ↔ ∀ (H : Type) [Group H] (b : Bases H), Hits b S → word b u = word b v := by
  constructor
  · intro eq H inst b hb
    exact equality_transfer kernel hb u v eq
  · intro all
    exact all G g hits

end TriangleWords
