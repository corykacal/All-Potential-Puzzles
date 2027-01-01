prelude
import Init

/-!
Four settings, with A,B carrying X and C,D carrying Y. The arrows
AC, AD, BC all carry i, while BD carries j. A comparison of settings
requires a map. Tied settings require maps in both directions.

We allow X and Y to have a binary operation, with every map preserving
that operation. For sets alone take the first projection as operation.
For groups use their products. No finiteness of the objects is needed.

The ranks count coordinates of the comparison order on the four
settings. Physical realization and passage from spaces to groups are
separate from this comparison problem.
-/

namespace FourSettings

inductive Site | A | B | C | D deriving DecidableEq
open Site

variable {X Y T : Type}

def Obj (X Y : Type) : Site → Type
  | A | B => X
  | C | D => Y

def Preserves (m : X → X → X) (n : Y → Y → Y) (f : X → Y) :=
  ∀ x y, f (m x y) = n (f x) (f y)

def Injective (i : X → Y) := ∀ ⦃x y⦄, i x = i y → x = y

def Invertible (i : X → Y) :=
  ∃ g : Y → X, (∀ x, g (i x) = x) ∧ ∀ y, i (g y) = y

structure Square (X Y : Type) where
  mul : X → X → X
  op : Y → Y → Y
  i : X → Y
  j : X → Y
  common : Preserves mul op i
  special : Preserves mul op j

def sets (i j : X → Y) : Square X Y :=
  ⟨fun a _ => a, fun a _ => a, i, j, fun _ _ => rfl, fun _ _ => rfl⟩

abbrev Rel := Site → Site → Prop

def Below [LE T] {n : Nat} (rank : Site → Fin n → T) (p q : Site) :=
  ∀ k, rank p k ≤ rank q k

structure Contains (R : Rel) : Prop where
  ac : R A C
  ad : R A D
  bc : R B C
  bd : R B D

namespace Square

variable (P : Square X Y)

def operation : (p : Site) → Obj X Y p → Obj X Y p → Obj X Y p
  | A | B => P.mul
  | C | D => P.op

structure Extension (R : Rel) where
  arrows : Contains R
  send : ∀ {p q}, R p q → Obj X Y p → Obj X Y q
  preserves : ∀ {p q} (h : R p q), Preserves (P.operation p) (P.operation q) (send h)
  same : ∀ {p} (h : R p p) (x : Obj X Y p), send h x = x
  comp : ∀ {p q r} (h : R p q) (k : R q r) (l : R p r) (x : Obj X Y p),
    send k (send h x) = send l x
  ac : ∀ x, send arrows.ac x = P.i x
  ad : ∀ x, send arrows.ad x = P.i x
  bc : ∀ x, send arrows.bc x = P.i x
  bd : ∀ x, send arrows.bd x = P.j x

def Fits (T : Type) [LE T] (n : Nat) :=
  ∃ rank : Site → Fin n → T, Nonempty (P.Extension (Below rank))

def Exact (T : Type) [LE T] (d : Nat) :=
  P.Fits T d ∧ ∀ n, P.Fits T n → d ≤ n

def Adjust (f : Y → Y) :=
  Preserves P.op P.op f ∧ (∀ x, f (P.i x) = P.i x) ∧ ∀ x, f (P.j x) = P.i x

def Adjustable := ∃ f, P.Adjust f

variable {P} {R : Rel}

namespace Extension

variable (F : P.Extension R)

include F

theorem no_ab (inj : Injective P.i) (ne : P.i ≠ P.j) : ¬ R A B := by
  intro h
  apply ne
  funext x
  have e := F.comp h F.arrows.bc F.arrows.ac x
  rw [F.bc,F.ac] at e
  have d := F.comp h F.arrows.bd F.arrows.ad x
  rw [F.bd,F.ad,inj e] at d
  exact d.symm

theorem no_ba (inj : Injective P.i) (ne : P.i ≠ P.j) : ¬ R B A := by
  intro h
  apply ne
  funext x
  have e := F.comp h F.arrows.ac F.arrows.bc x
  rw [F.ac,F.bc] at e
  have d := F.comp h F.arrows.ad F.arrows.bd x
  rw [F.ad,F.bd,inj e] at d
  exact d

theorem no_cd (ne : P.i ≠ P.j) : ¬ R C D := by
  intro h
  apply ne
  funext x
  have a := F.comp F.arrows.ac h F.arrows.ad x
  have b := F.comp F.arrows.bc h F.arrows.bd x
  rw [F.ac,F.ad] at a
  rw [F.bc,F.bd] at b
  exact a.symm.trans b

theorem adjustment (h : R D C) : P.Adjust (F.send h) := by
  refine ⟨F.preserves h,?_,?_⟩
  · intro x
    have a := F.comp F.arrows.ad h F.arrows.ac x
    rw [F.ad,F.ac] at a
    exact a
  intro x
  have b := F.comp F.arrows.bd h F.arrows.bc x
  rw [F.bd,F.bc] at b
  exact b

theorem inverse (ca : R C A) (aa : R A A) (cc : R C C) : Invertible P.i := by
  refine ⟨F.send ca,?_,?_⟩
  · intro x
    have a := F.comp F.arrows.ac ca aa x
    rw [F.ac,F.same] at a
    exact a
  intro y
  have b := F.comp ca F.arrows.ac cc y
  rw [F.ac,F.same] at b
  exact b

end Extension

/-- One way to realize a relation without top-to-bottom arrows.
    The optional map D to C is f. -/
def Permit (P : Square X Y) (f : Y → Y) : Rel
  | A, B | B, A => P.i = P.j
  | C, D => P.i = P.j ∧ f = id
  | D, C => P.Adjust f
  | C, A | C, B | D, A | D, B => False
  | _, _ => True

def route (P : Square X Y) (f : Y → Y) :
    (p q : Site) → P.Permit f p q → Obj X Y p → Obj X Y q
  | A, C, _ | A, D, _ | B, C, _ => P.i
  | B, D, _ => P.j
  | D, C, _ => f
  | C, A, h | C, B, h | D, A, h | D, B, h => False.elim h
  | A, A, _ | A, B, _ | B, A, _ | B, B, _ => id
  | C, C, _ | C, D, _ | D, D, _ => id

theorem route_preserves (f : Y → Y) {p q : Site} (h : P.Permit f p q) :
    Preserves (P.operation p) (P.operation q) (P.route f p q h) := by
  cases p <;> cases q <;> first
    | exact P.common
    | exact P.special
    | exact h.1
    | exact fun _ _ => rfl
    | exact False.elim h

theorem route_comp (f : Y → Y) {p q r : Site} (h : P.Permit f p q)
    (k : P.Permit f q r) (l : P.Permit f p r) (x : Obj X Y p) :
    P.route f q r k (P.route f p q h x) = P.route f p r l x := by
  cases p <;> cases q <;> cases r <;> first | rfl | exact False.elim h | exact False.elim k | skip
  all_goals simp only [Permit,route,id_eq] at *
  all_goals first
    | exact congrFun h x
    | exact congrFun h.symm x
    | exact congrFun k.1 x
    | exact congrFun k.1.symm x
    | exact k.2.1 x
    | exact k.2.2 x
    | rw [h.2]; rfl
    | rw [k.2]; rfl

def realize (f : Y → Y) (arrows : Contains R) (ok : ∀ p q, R p q → P.Permit f p q) :
    P.Extension R where
  arrows := arrows
  send := fun {p q} h => P.route f p q (ok p q h)
  preserves := fun h => route_preserves f _
  same := by intro p h x; cases p <;> rfl
  comp := fun _ _ _ x => route_comp f _ _ _ x
  ac := fun _ => rfl
  ad := fun _ => rfl
  bc := fun _ => rfl
  bd := fun _ => rfl

/-- In the equal-arrow case, tying all four settings requires an
    actual inverse from top to bottom. -/
def tie (i : X → Y) (g : Y → X) : (p q : Site) → Obj X Y p → Obj X Y q
  | A, C | A, D | B, C | B, D => i
  | C, A | C, B | D, A | D, B => g
  | A, A | A, B | B, A | B, B => id
  | C, C | C, D | D, C | D, D => id

theorem all_tied (eq : P.i = P.j) (inv : Invertible P.i) (arrows : Contains R) :
    Nonempty (P.Extension R) := by
  obtain ⟨g,left,right⟩ := inv
  have backward : Preserves P.op P.mul g := by
    intro y z
    have e := P.common (g y) (g z)
    rw [right,right] at e
    rw [← e,left]
  refine ⟨⟨arrows,fun {p q} _ => tie P.i g p q,?_,?_,?_,
    fun _ => rfl,fun _ => rfl,fun _ => rfl,congrFun eq⟩⟩
  · intro p q _
    cases p <;> cases q <;> first | exact P.common | exact backward | exact fun _ _ => rfl
  · intro p _ _
    cases p <;> rfl
  intro p q r _ _ _ x
  cases p <;> cases q <;> cases r <;> first | rfl | exact left x | exact right x

theorem zero_iff (P : Square X Y) (T : Type) [LE T] :
    P.Fits T 0 ↔ P.i = P.j ∧ Invertible P.i := by
  constructor
  · rintro ⟨rank,⟨F⟩⟩
    have tied : ∀ p q, Below rank p q := fun _ _ k => Fin.elim0 k
    exact ⟨Classical.byContradiction (fun ne => F.no_cd ne (tied _ _)),
      F.inverse (tied _ _) (tied _ _) (tied _ _)⟩
  rintro ⟨eq,inv⟩
  refine ⟨fun _ k => Fin.elim0 k,all_tied eq inv ?_⟩
  constructor <;> exact fun k => Fin.elim0 k

/-- The lower bound for one coordinate requires only totality.
    In particular the axis may have arbitrary ties. -/
theorem scalar_forces [LE T] (total : ∀ x y : T, x ≤ y ∨ y ≤ x)
    (inj : Injective P.i) (rank : Site → T)
    (F : P.Extension (fun p q => rank p ≤ rank q)) : P.i = P.j := by
  by_cases eq : P.i = P.j
  · exact eq
  rcases total (rank A) (rank B) with ab | ba
  · exact False.elim (F.no_ab inj eq ab)
  exact False.elim (F.no_ba inj eq ba)

theorem one_forces [LE T] (total : ∀ x y : T, x ≤ y ∨ y ≤ x)
    (inj : Injective P.i) (h : P.Fits T 1) : P.i = P.j := by
  obtain ⟨rank,⟨F⟩⟩ := h
  by_cases eq : P.i = P.j
  · exact eq
  have unique : ∀ k : Fin 1, k = 0 := by intro k; omega
  rcases total (rank A 0) (rank B 0) with ab | ba
  · exact False.elim (F.no_ab inj eq (fun k => by rw [unique k]; exact ab))
  exact False.elim (F.no_ba inj eq (fun k => by rw [unique k]; exact ba))

theorem two_lower [LE T] {n : Nat} (total : ∀ x y : T, x ≤ y ∨ y ≤ x)
    (inj : Injective P.i) (ne : P.i ≠ P.j) (h : P.Fits T n) : 2 ≤ n := by
  by_cases empty : n = 0
  · subst n
    exact False.elim (ne ((P.zero_iff T).mp h).1)
  by_cases one : n = 1
  · subst n
    exact False.elim (ne (one_forces total inj h))
  omega

def bit (low high : T) : Site → Fin 1 → T
  | A, _ | B, _ => low
  | C, _ | D, _ => high

theorem one_upper [LE T] {low high : T} (lh : low ≤ high) (hl : ¬ high ≤ low)
    (eq : P.i = P.j) : P.Fits T 1 := by
  have good : P.Adjust id := ⟨fun _ _ => rfl,fun _ => rfl,fun x => congrFun eq.symm x⟩
  refine ⟨bit low high,⟨realize id ?_ ?_⟩⟩
  · constructor <;> exact fun _ => lh
  intro p q le
  cases p <;> cases q <;> first
    | exact True.intro
    | exact eq
    | exact good
    | exact ⟨eq,rfl⟩
    | exact False.elim (hl (le 0))

theorem one_exact [LE T] {low high : T} (lh : low ≤ high) (hl : ¬ high ≤ low)
    (eq : P.i = P.j) (notIso : ¬ Invertible P.i) :
    P.Exact T 1 := by
  refine ⟨one_upper lh hl eq,?_⟩
  intro n h
  cases n with
  | zero => exact False.elim (notIso ((P.zero_iff T).mp h).2)
  | succ n => omega

/-- Two three-level axes recover exactly the four arrows, requiring
    no auxiliary homomorphism. -/
def ternary : Site → Fin 2 → Nat
  | A, k => if k.val = 0 then 1 else 0
  | B, k => if k.val = 0 then 0 else 1
  | C, k => if k.val = 0 then 2 else 1
  | D, k => if k.val = 0 then 1 else 2

theorem two_upper (P : Square X Y) : P.Fits Nat 2 := by
  refine ⟨ternary,⟨realize id ?_ ?_⟩⟩
  · constructor <;> unfold Below <;> decide
  intro p q h
  unfold Below at h
  cases p <;> cases q <;> first | exact True.intro | exfalso; revert h; decide

theorem two_exact (inj : Injective P.i) (ne : P.i ≠ P.j) : P.Exact Nat 2 :=
  ⟨P.two_upper,fun _ => two_lower Nat.le_total inj ne⟩

section Binary

variable {n : Nat} {rank : Site → Fin n → Bool}

theorem separated {p q : Site} (no : ¬ Below rank p q) :
    ∃ x, rank p x = true ∧ rank q x = false := by
  apply Classical.byContradiction
  intro never
  apply no
  intro x
  cases a : rank p x <;> cases b : rank q x <;> first
    | decide
    | exact False.elim (never ⟨x,a,b⟩)

theorem raised {p q : Site} {x : Fin n} (h : Below rank p q) (yes : rank p x = true) :
    rank q x = true := by
  have step := h x
  rw [yes] at step
  cases eq : rank q x with
  | false => rw [eq] at step; exact False.elim ((by decide : ¬ true ≤ false) step)
  | true => rfl

theorem different {p : Site} {x y : Fin n} (yes : rank p x = true) (no : rank p y = false) :
    x ≠ y := by
  intro e
  subst x
  exact Bool.noConfusion (yes.symm.trans no)

/-- Two binary axes leave only one place above two incomparable
    bottom settings. Both tops have every bit on. -/
theorem tied_tops {rank : Site → Fin 2 → Bool} (required : Contains (Below rank))
    (ab : ¬ Below rank A B) (ba : ¬ Below rank B A) :
    ∀ x, rank C x = true ∧ rank D x = true := by
  obtain ⟨u,a,b⟩ := separated ab
  obtain ⟨v,d,_⟩ := separated ba
  have distinct := different d b
  intro x
  by_cases same : x = u
  · subst x
    exact ⟨raised required.ac a,raised required.ad a⟩
  have other : x = v := by omega
  subst x
  exact ⟨raised required.bc d,raised required.bd d⟩

/-- Distinguishing C from D needs a third bit. If D cannot map back
    to C, a separate fourth bit is necessary in the opposite direction. -/
theorem binary_lower (inj : Injective P.i) (ne : P.i ≠ P.j) (h : P.Fits Bool n) :
    3 ≤ n ∧ (¬ P.Adjustable → 4 ≤ n) := by
  obtain ⟨rank,⟨F⟩⟩ := h
  obtain ⟨u,a,b⟩ := separated (F.no_ab inj ne)
  obtain ⟨v,b',_⟩ := separated (F.no_ba inj ne)
  obtain ⟨w,c,d⟩ := separated (F.no_cd ne)
  have uv := different b' b
  have uw := different (raised F.arrows.ad a) d
  have vw := different (raised F.arrows.bd b') d
  refine ⟨by omega,?_⟩
  intro no
  have missing : ¬ Below rank D C := fun dc => no ⟨F.send dc,F.adjustment dc⟩
  obtain ⟨z,_,e⟩ := separated missing
  have uz := different (raised F.arrows.ac a) e
  have vz := different (raised F.arrows.bc b') e
  have wz := different c e
  omega

def three : Site → Fin 3 → Bool
  | A, k => decide (k.val = 0)
  | B, k => decide (k.val = 1)
  | D, k => decide (k.val < 2)
  | C, _ => true

def four : Site → Fin 4 → Bool
  | A, k => decide (k.val = 0)
  | B, k => decide (k.val = 1)
  | C, k => decide (k.val ≠ 3)
  | D, k => decide (k.val ≠ 2)

theorem three_upper (adjust : P.Adjustable) : P.Fits Bool 3 := by
  obtain ⟨f,hf⟩ := adjust
  refine ⟨three,⟨realize f ?_ ?_⟩⟩
  · constructor <;> unfold Below <;> decide
  intro p q h
  unfold Below at h
  cases p <;> cases q <;> first
    | exact True.intro
    | exact hf
    | exfalso; revert h; decide

theorem four_upper (P : Square X Y) : P.Fits Bool 4 := by
  refine ⟨four,⟨realize id ?_ ?_⟩⟩
  · constructor <;> unfold Below <;> decide
  intro p q h
  unfold Below at h
  cases p <;> cases q <;> first | exact True.intro | exfalso; revert h; decide

theorem three_iff (inj : Injective P.i) (ne : P.i ≠ P.j) :
    P.Exact Bool 3 ↔ P.Adjustable := by
  constructor
  · intro cost
    apply Classical.byContradiction
    intro no
    have impossible := (binary_lower inj ne cost.1).2 no
    omega
  exact fun back => ⟨three_upper back,fun _ h => (binary_lower inj ne h).1⟩

theorem four_exact (inj : Injective P.i) (ne : P.i ≠ P.j)
    (missing : ¬ P.Adjustable) : P.Exact Bool 4 :=
  ⟨P.four_upper,fun _ h => (binary_lower inj ne h).2 missing⟩

end Binary

/-- With two axes, one binary, a return map is necessary. Incomparability
    of the bottom pair already uses up both levels on the binary axis.
    The remaining, totally ordered axis must compare the tops. -/
def Mixed (T : Type) [LE T] (P : Square X Y) :=
  ∃ (bit : Site → Bool) (axis : Site → T),
    Nonempty (P.Extension (fun p q => bit p ≤ bit q ∧ axis p ≤ axis q))

theorem mixed_forces [LE T] (total : ∀ x y : T, x ≤ y ∨ y ≤ x)
    (inj : Injective P.i) (ne : P.i ≠ P.j) (h : Mixed T P) : P.Adjustable := by
  obtain ⟨bit,axis,⟨F⟩⟩ := h
  have used : bit A = true ∨ bit B = true := by
    cases a : bit A <;> cases b : bit B <;> simp
    rcases total (axis A) (axis B) with ab | ba
    · exact F.no_ab inj ne ⟨by rw [a,b]; decide,ab⟩
    exact F.no_ba inj ne ⟨by rw [a,b]; decide,ba⟩
  have cap : ∀ x : Bool, true ≤ x → x = true := by decide
  have top : bit C = true ∧ bit D = true := by
    rcases used with a | b
    · exact ⟨cap _ (a ▸ F.arrows.ac.1),cap _ (a ▸ F.arrows.ad.1)⟩
    exact ⟨cap _ (b ▸ F.arrows.bc.1),cap _ (b ▸ F.arrows.bd.1)⟩
  rcases total (axis C) (axis D) with cd | dc
  · exact False.elim (F.no_cd ne ⟨by rw [top.1,top.2]; decide,cd⟩)
  exact ⟨_,F.adjustment ⟨by rw [top.1,top.2]; decide,dc⟩⟩

def short : Site → Bool
  | A => false
  | B | C | D => true

def long : Site → Nat
  | B => 0
  | A | D => 1
  | C => 2

theorem mixed_iff (inj : Injective P.i) (ne : P.i ≠ P.j) :
    Mixed Nat P ↔ P.Adjustable := by
  refine ⟨mixed_forces Nat.le_total inj ne,?_⟩
  rintro ⟨f,good⟩
  refine ⟨short,long,⟨realize f ?_ ?_⟩⟩
  · constructor <;> decide
  intro p q h
  cases p <;> cases q <;> first
    | exact True.intro
    | exact good
    | exfalso; revert h; decide

theorem zero_exact (P : Square X Y) (T : Type) [LE T] :
    P.Exact T 0 ↔ P.i = P.j ∧ Invertible P.i :=
  ⟨fun cost => (P.zero_iff T).mp cost.1,
   fun h => ⟨(P.zero_iff T).mpr h,fun n _ => Nat.zero_le n⟩⟩

theorem one_both (eq : P.i = P.j) (notIso : ¬ Invertible P.i) :
    P.Exact Nat 1 ∧ P.Exact Bool 1 :=
  ⟨one_exact (by decide : (0 : Nat) ≤ 1) (by decide) eq notIso,
   one_exact (by decide : false ≤ true) (by decide) eq notIso⟩

theorem ranked (inj : Injective P.i) (ne : P.i ≠ P.j) (adjust : P.Adjustable) :
    P.Exact Nat 2 ∧ P.Exact Bool 3 :=
  ⟨two_exact inj ne,(three_iff inj ne).mpr adjust⟩

end Square

/-- For sets, a return map exists exactly when j is injective and
    the images of i and j intersect only at matching indices. -/
theorem set_adjustable {i j : X → Y} (inj : Injective i) :
    (sets i j).Adjustable ↔ Injective j ∧ ∀ x y, i x = j y → x = y := by
  constructor
  · rintro ⟨f,_,a,b⟩
    change ∀ x, f (i x) = i x at a
    change ∀ x, f (j x) = i x at b
    constructor
    · intro x y eq
      exact inj ((b x).symm.trans ((congrArg f eq).trans (b y)))
    intro x y eq
    exact inj ((a x).symm.trans ((congrArg f eq).trans (b y)))
  rintro ⟨other,meet⟩
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let f : Y → Y := fun y => if h : ∃ x, j x = y then i (Classical.choose h) else y
  refine ⟨f,fun _ _ => rfl,?_,?_⟩
  · intro x
    change f (i x) = i x
    dsimp only [f]
    split
    · next h => exact congrArg i (meet x _ (Classical.choose_spec h).symm).symm
    rfl
  intro x
  change f (j x) = i x
  dsimp only [f]
  split
  · next h => exact congrArg i (other (Classical.choose_spec h))
  next no => exact False.elim (no ⟨x,rfl⟩)

theorem four_needed : (sets (id : Bool → Bool) Bool.not).Exact Bool 4 := by
  have inj : Injective (id : Bool → Bool) := fun _ _ h => h
  have ne : (id : Bool → Bool) ≠ Bool.not := by
    intro e
    have h := congrFun e false
    contradiction
  apply Square.four_exact inj ne
  intro back
  have clash := ((set_adjustable inj).mp back).2 false true rfl
  contradiction

/-- In the intended group application pow n is the nth power of the
    twist word. These laws suffice and make no assumptions about how
    the original word is described or its identity tested. -/
structure Twist (G : Type) where
  mul : G → G → G
  unit : G
  right : ∀ x, mul x unit = x
  pow : Int → G
  zero : pow 0 = unit
  add : ∀ n m, pow (n+m) = mul (pow n) (pow m)

namespace Twist

variable {G : Type} (W : Twist G)

def op (x y : Int × G) := (x.1 + y.1,W.mul x.2 y.2)
def common (n : Int) := (n,W.unit)
def special (n : Int) := (n,W.pow n)
def forget (x : Int × G) := (x.1,W.unit)

def diagram : Square Int (Int × G) where
  mul := (· + ·)
  op := W.op
  i := W.common
  j := W.special
  common := by intro n m; simp [common,op,W.right]
  special := by intro n m; simp [special,op,W.add]

theorem inject : Injective W.diagram.i := by
  intro a b eq
  exact congrArg Prod.fst eq

theorem noninvertible (extra : ∃ w, w ≠ W.unit) : ¬ Invertible W.diagram.i := by
  obtain ⟨w,ne⟩ := extra
  rintro ⟨g,_,right⟩
  exact ne (congrArg Prod.snd (right (0,w))).symm

theorem return_map : W.diagram.Adjust W.forget := by
  refine ⟨?_,fun _ => rfl,fun _ => rfl⟩
  intro x y
  change W.forget (W.op x y) = W.op (W.forget x) (W.forget y)
  simp [forget,op,W.right]

theorem generator : W.diagram.i = W.diagram.j ↔ W.pow 1 = W.unit := by
  constructor
  · intro eq
    exact congrArg Prod.snd (congrFun eq 1).symm
  intro one
  have periodic (n : Int) : W.pow (n+1) = W.pow n := by rw [W.add,one,W.right]
  have fixed (k : Nat) : W.pow k = W.unit ∧ W.pow (-(k : Int)) = W.unit := by
    induction k with
    | zero => exact ⟨W.zero,by simpa using W.zero⟩
    | succ k ih =>
      constructor
      · rw [Int.ofNat_succ,periodic,ih.1]
      have eq : -((k+1 : Nat) : Int) + 1 = -(k : Int) := by omega
      rw [← periodic (-((k+1 : Nat) : Int)),eq,ih.2]
  funext n
  have atN : W.pow n = W.unit := by
    rcases Int.le_total 0 n with nonneg | neg
    · rw [← Int.toNat_of_nonneg nonneg]
      exact (fixed _).1
    have negEq : -((-n).toNat : Int) = n := by
      rw [Int.toNat_of_nonneg (Int.neg_nonneg_of_nonpos neg),Int.neg_neg]
    rw [← negEq]
    exact (fixed _).2
  change W.common n = W.special n
  simp [common,special,atN]

theorem untwisted (extra : ∃ w, w ≠ W.unit) (one : W.pow 1 = W.unit) :
    W.diagram.Exact Nat 1 ∧ W.diagram.Exact Bool 1 :=
  Square.one_both (W.generator.mpr one) (W.noninvertible extra)

theorem twisted (ne : W.pow 1 ≠ W.unit) :
    W.diagram.Exact Nat 2 ∧ W.diagram.Exact Bool 3 :=
  Square.ranked W.inject (fun eq => ne (W.generator.mp eq)) ⟨_,W.return_map⟩

theorem one_iff (T : Type) [LE T] (total : ∀ x y : T, x ≤ y ∨ y ≤ x)
    {low high : T} (lh : low ≤ high) (hl : ¬ high ≤ low) :
    W.diagram.Fits T 1 ↔ W.pow 1 = W.unit :=
  ⟨fun h => W.generator.mp (Square.one_forces total W.inject h),
   fun eq => Square.one_upper lh hl (W.generator.mpr eq)⟩

end Twist

/-!
An obstruction with weaker hypotheses. Keep representatives for the
four prescribed arrows but only require agreement up to a relation on
the target for two-step composites ending at C or D. For example, the
relation may be conjugacy when the common image is central.
-/

namespace Square

structure Loose (P : Square X Y) (agree : Y → Y → Prop) (R : Rel) where
  arrows : Contains R
  send : ∀ {p q}, R p q → Obj X Y p → Obj X Y q
  ac : ∀ x, send arrows.ac x = P.i x
  ad : ∀ x, send arrows.ad x = P.i x
  bc : ∀ x, send arrows.bc x = P.i x
  bd : ∀ x, send arrows.bd x = P.j x
  viaC : ∀ {p q} (h : R p q) (k : R q C) (l : R p C) (x : Obj X Y p),
    agree (send k (send h x)) (send l x)
  viaD : ∀ {p q} (h : R p q) (k : R q D) (l : R p D) (x : Obj X Y p),
    agree (send k (send h x)) (send l x)

structure Rigid (P : Square X Y) (agree : Y → Y → Prop) : Prop where
  left : ∀ x y, agree (P.i x) y → P.i x = y
  right : ∀ x y, agree y (P.i x) → y = P.i x

variable {P : Square X Y} {agree : Y → Y → Prop} {R : Rel}

theorem loose_obstruction (F : P.Loose agree R) (fixed : P.Rigid agree)
    (inj : Injective P.i) (ne : P.i ≠ P.j) : ¬ R A B ∧ ¬ R B A ∧ ¬ R C D := by
  refine ⟨?_,?_,?_⟩
  · intro ab
    apply ne
    funext x
    have h := F.viaC ab F.arrows.bc F.arrows.ac x
    have k := F.viaD ab F.arrows.bd F.arrows.ad x
    rw [F.bc,F.ac] at h
    rw [F.bd,F.ad,inj (fixed.right _ _ h)] at k
    exact (fixed.right _ _ k).symm
  · intro ba
    apply ne
    funext x
    have h := F.viaC ba F.arrows.ac F.arrows.bc x
    have k := F.viaD ba F.arrows.ad F.arrows.bd x
    rw [F.ac,F.bc] at h
    rw [F.ad,F.bd,inj (fixed.right _ _ h)] at k
    exact fixed.left _ _ k
  intro cd
  apply ne
  funext x
  have h := F.viaD F.arrows.ac cd F.arrows.ad x
  have k := F.viaD F.arrows.bc cd F.arrows.bd x
  rw [F.ac,F.ad] at h
  rw [F.bc,F.bd,fixed.right _ _ h] at k
  exact fixed.left _ _ k

theorem loose_scalar [LE T] (total : ∀ x y : T, x ≤ y ∨ y ≤ x)
    (fixed : P.Rigid agree) (inj : Injective P.i) (ne : P.i ≠ P.j)
    (rank : Site → T) (F : P.Loose agree (fun p q => rank p ≤ rank q)) : False := by
  obtain ⟨ab,ba,_⟩ := loose_obstruction F fixed inj ne
  exact (total (rank A) (rank B)).elim ab ba

theorem loose_binary (fixed : P.Rigid agree) (inj : Injective P.i) (ne : P.i ≠ P.j)
    (rank : Site → Fin 2 → Bool) (F : P.Loose agree (Below rank)) : False := by
  obtain ⟨ab,ba,cd⟩ := loose_obstruction F fixed inj ne
  have ties := tied_tops F.arrows ab ba
  apply cd
  intro k
  rw [(ties k).1,(ties k).2]
  decide

end Square

namespace Twist

variable {G : Type} (W : Twist G)

/-- For a group this relation is conjugacy. Only cancellation and
    the unit laws enter the proof of rigidity. -/
def conjugate (x y : Int × G) := ∃ z, W.op x z = W.op z y

structure Cancellation : Prop where
  leftUnit : ∀ x, W.mul W.unit x = x
  cancelLeft : ∀ a b c, W.mul a b = W.mul a c → b = c
  cancelRight : ∀ a b c, W.mul b a = W.mul c a → b = c

theorem central (laws : W.Cancellation) : W.diagram.Rigid W.conjugate := by
  constructor
  · rintro n ⟨m,g⟩ ⟨⟨k,s⟩,eq⟩
    change W.op (W.common n) (k,s) = W.op (k,s) (m,g) at eq
    have a : n+k = k+m := congrArg Prod.fst eq
    have b : W.mul W.unit s = W.mul s g := congrArg Prod.snd eq
    rw [laws.leftUnit] at b
    exact Prod.ext (show n = m by omega)
      (laws.cancelLeft s W.unit g ((W.right s).trans b))
  rintro n ⟨m,g⟩ ⟨⟨k,s⟩,eq⟩
  change W.op (m,g) (k,s) = W.op (k,s) (W.common n) at eq
  have a : m+k = k+n := congrArg Prod.fst eq
  have b : W.mul g s = W.mul s W.unit := congrArg Prod.snd eq
  rw [W.right] at b
  exact Prod.ext (show m = n by omega)
    (laws.cancelRight s g W.unit (b.trans (laws.leftUnit s).symm))

theorem modulo_conjugacy (laws : W.Cancellation) (ne : W.pow 1 ≠ W.unit) {R : Rel}
    (F : W.diagram.Loose W.conjugate R) : ¬ R A B ∧ ¬ R B A ∧ ¬ R C D :=
  Square.loose_obstruction F (W.central laws) W.inject (fun e => ne (W.generator.mp e))

end Twist
end FourSettings
