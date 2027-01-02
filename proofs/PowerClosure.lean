/-!
Prepend ThreePass.lean. Algebraic obstruction from research/words/power_simple.md.

A multiplicatively closed family can sit inside a product of two commuting
families (commuting within each family) only if its commutators commute.
The families themselves need not be subgroups. No finiteness assumptions.

The local version only asks for a portion of the multiplication table.
In the five-letter example, twelve different outputs suffice. We compare
the commutators of h,k and k,hk, with h=(0 1 2 3 4), k=(0 4 2).
The required outputs are e, h, k, hk, kh, khk, hkk, hhk, kk, khhk, khkk,
hkkh. This obstruction applies inside any faithful copy. It does not
establish minimality or verify the 110-slot matrix construction.
-/
namespace PowerClosure

open ThreePass ThreePass.Group

variable {I G : Type} [Group G]

theorem inv_uni {a b : G} (h : a*b=1) : b = inv a :=
  cancel_left (h.trans (rinv a).symm)

theorem inv_mul (a b : G) : inv (a*b) = inv b * inv a := by
  symm
  apply inv_uni
  rw [← assoc,assoc a b,rinv,right,rinv]

theorem inverse_swap {b c : G} (hb : b*c=c*b) : inv b*c=c*inv b := by
  apply cancel_left (z := b)
  rw [← assoc,rinv,left,← assoc,hb,assoc,rinv,right]

theorem quotient_swap {a b c : G} (ha : a*c=c*a) (hb : b*c=c*b) :
    a*inv b*c=c*(a*inv b) := by
  rw [assoc,inverse_swap hb,← assoc,ha,assoc]

def comm (s t : G) := inv (s*t)*(t*s)

/-- An indexed, product-closed collection. Indices need not be unique. -/
structure Table (I G : Type) [Group G] where
  val : I → G
  pair : I → I → I
  mul : ∀ s t, val (pair s t) = val s * val t

/-- A candidate decomposition. Only the entries used by the proof must fit. -/
structure Split (T : Table I G) where
  a : I → G
  b : I → G
  aa : ∀ s t, a s * a t = a t * a s
  bb : ∀ s t, b s * b t = b t * b s

namespace Split

variable {T : Table I G} (L : Split T)

def Fits (s : I) := T.val s = L.a s * L.b s

def F (s t : I) := L.a s * T.val t * L.b s
def E (s t : I) := inv (T.val s) * L.F s t * inv (T.val t)

theorem symm {s t : I} (hs : L.Fits s) (ht : L.Fits t) : L.F s t = L.F t s := by
  unfold Fits at hs ht
  rw [F,F,ht,hs,← assoc,← assoc (L.a t),L.aa s t,
      assoc,assoc _ (L.b s),L.bb t s]

theorem second {s : I} (t u : I) (hs : L.Fits s) :
    L.F s (T.pair t u) = L.F s t * inv (T.val s) * L.F s u := by
  unfold Fits at hs
  simp only [F,T.mul,hs,inv_mul]
  rw [assoc (L.a s * T.val t), ← assoc (L.b s),rinv,left,
    assoc (L.a s * T.val t), ← assoc (inv (L.a s)),← assoc (inv (L.a s)),linv,left]
  simp only [assoc]

theorem first {s r t : I} (hs : L.Fits s) (hr : L.Fits r) (ht : L.Fits t)
    (hsr : L.Fits (T.pair s r)) :
    L.F (T.pair s r) t = L.F s t * inv (T.val t) * L.F r t := by
  rw [L.symm hsr ht,L.second s r ht,L.symm ht hs,L.symm ht hr]

/-- Expanding the same rectangle in the two possible directions forces
    all its crossing errors to commute. -/
theorem errors_commute {s u t r : I}
    (hs : L.Fits s) (hu : L.Fits u) (ht : L.Fits t) (hr : L.Fits r)
    (hsr : L.Fits (T.pair s r)) (htu : L.Fits (T.pair t u)) :
    L.E s u * L.E t r = L.E t r * L.E s u := by
  have row : L.F (T.pair s r) (T.pair t u) =
      L.F s t * (L.E s u * L.E t r) * L.F r u := by
    rw [L.first hs hr htu hsr,L.second t u hs,L.second t u hr,T.mul,inv_mul,L.symm hr ht]
    simp only [E,assoc]
  have col : L.F (T.pair s r) (T.pair t u) =
      L.F s t * (L.E t r * L.E s u) * L.F r u := by
    rw [L.second t u hsr,L.first hs hr ht hsr,L.first hs hr hu hsr,T.mul,inv_mul,L.symm hr ht]
    simp only [E,assoc]
  exact cancel_left (cancel_right (row.symm.trans col))

def D (s t : I) := inv (T.val s * T.val t) * L.F s t

/-- This quotient avoids constructing the normal closure of the errors. -/
theorem D_eq {s t : I} (hs : L.Fits s) (ht : L.Fits t) (hst : L.Fits (T.pair s t)) :
    L.D s t = L.E (T.pair s t) t * inv (L.E t t) := by
  apply cancel_right (z := L.E t t)
  rw [assoc,linv,right]
  simp only [D,E,L.first hs ht ht hst,T.mul,assoc]

/-- For the ordered pair s,t a comparison needs the four rows s,t,st,ts.
    The only products across pairs multiply one of these rows by u or v. -/
def rows (T : Table I G) (s t : I) := [s,t,T.pair s t,T.pair t s]

def patch (T : Table I G) (s t u v : I) :=
  (rows T s t).bind (fun i => [i,T.pair i u,T.pair i v])

def Ready (s t u v : I) := ∀ i, i ∈ patch T s t u v → L.Fits i

theorem ready_row {s t u v i : I} (h : L.Ready s t u v) (hi : i ∈ rows T s t) :
    L.Fits i ∧ L.Fits (T.pair i u) ∧ L.Fits (T.pair i v) := by
  have good : ∀ j, j ∈ [i,T.pair i u,T.pair i v] → L.Fits j := by
    intro j hj
    exact h j (List.mem_bind.mpr ⟨i,hi,hj⟩)
  exact ⟨good _ (by simp),good _ (by simp),good _ (by simp)⟩

theorem swap_rows {s t u v : I} (h : L.Ready s t u v) : L.Ready t s u v := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := List.mem_bind.mp hi
  apply h
  refine List.mem_bind.mpr ⟨j,?_,hij⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hj ⊢
  rcases hj with rfl|rfl|rfl|rfl <;> simp

theorem swap_columns {s t u v : I} (h : L.Ready s t u v) : L.Ready s t v u := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := List.mem_bind.mp hi
  apply h
  refine List.mem_bind.mpr ⟨j,hj,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hij ⊢
  rcases hij with rfl|rfl|rfl <;> simp

theorem D_commute {s t u v : I} (h : L.Ready s t u v) (k : L.Ready u v s t) :
    L.D s t * L.D u v = L.D u v * L.D s t := by
  have hs := L.ready_row (i := s) h (by simp [rows])
  have ht := L.ready_row (i := t) h (by simp [rows])
  have hst := L.ready_row (i := T.pair s t) h (by simp [rows])
  have hu := L.ready_row (i := u) k (by simp [rows])
  have hv := L.ready_row (i := v) k (by simp [rows])
  have huv := L.ready_row (i := T.pair u v) k (by simp [rows])
  rw [L.D_eq hs.1 ht.1 hst.1,L.D_eq hu.1 hv.1 huv.1]
  apply quotient_swap
  · exact (quotient_swap (L.errors_commute huv.1 hv.1 hst.1 ht.1 huv.2.2 hst.2.2)
      (L.errors_commute hv.1 hv.1 hst.1 ht.1 hv.2.2 hst.2.2)).symm
  · exact (quotient_swap (L.errors_commute huv.1 hv.1 ht.1 ht.1 huv.2.2 ht.2.2)
      (L.errors_commute hv.1 hv.1 ht.1 ht.1 hv.2.2 ht.2.2)).symm

theorem comm_eq {s t : I} (hs : L.Fits s) (ht : L.Fits t) :
    comm (T.val s) (T.val t) = L.D s t * inv (L.D t s) := by
  apply cancel_right (z := L.D t s)
  rw [assoc,linv,right,D,D,comm,L.symm ht hs,
    assoc,← assoc (T.val t * T.val s),rinv,left]

theorem local_obstruction {s t u v : I} (h : L.Ready s t u v) (k : L.Ready u v s t) :
    comm (T.val s) (T.val t) * comm (T.val u) (T.val v) =
    comm (T.val u) (T.val v) * comm (T.val s) (T.val t) := by
  have hs := L.ready_row (i := s) h (by simp [rows])
  have ht := L.ready_row (i := t) h (by simp [rows])
  have hu := L.ready_row (i := u) k (by simp [rows])
  have hv := L.ready_row (i := v) k (by simp [rows])
  rw [L.comm_eq hs.1 ht.1,L.comm_eq hu.1 hv.1]
  apply quotient_swap
  · exact (quotient_swap (L.D_commute k h)
      (L.D_commute (L.swap_rows k) (L.swap_columns h))).symm
  · exact (quotient_swap (L.D_commute (L.swap_columns k) (L.swap_rows h))
      (L.D_commute (L.swap_columns (L.swap_rows k)) (L.swap_columns (L.swap_rows h)))).symm

theorem commutators (all : ∀ i, L.Fits i) (s t u v : I) :
    comm (T.val s) (T.val t) * comm (T.val u) (T.val v) =
    comm (T.val u) (T.val v) * comm (T.val s) (T.val t) :=
  L.local_obstruction (fun i _ => all i) (fun i _ => all i)

end Split

/-- All words in commutators, including inverses. -/
inductive Derived (T : Table I G) : G → Prop
  | one : Derived T 1
  | basic (s t : I) : Derived T (comm (T.val s) (T.val t))
  | mul {x y : G} : Derived T x → Derived T y → Derived T (x*y)
  | inverse {x : G} : Derived T x → Derived T (inv x)

theorem derived_swap {T : Table I G} {x y : G} (h : Derived T x)
    (base : ∀ s t, comm (T.val s) (T.val t) * y = y * comm (T.val s) (T.val t)) :
    x*y = y*x := by
  induction h with
  | one => rw [left,right]
  | basic s t => exact base s t
  | mul h k ih ik => rw [assoc,ik,← assoc,ih,assoc]
  | inverse _ ih => exact inverse_swap ih

theorem metabelian {T : Table I G} (L : Split T) (all : ∀ i, L.Fits i) {x y : G}
    (h : Derived T x) (k : Derived T y) : x*y = y*x := by
  apply derived_swap h
  intro s t
  exact (derived_swap k (fun u v => L.commutators all u v s t)).symm

/-- A two-scan test on a unary parameter permits arbitrary fixed separators. -/
structure Two (G : Type) where
  l : G
  x : G
  c : G
  y : G
  r : G

namespace Two

variable (M : Two G)

def eval (n : Nat) := M.l * power M.x n * M.c * power M.y n * M.r
def shift (b x : G) (p n : Nat) := conjugate b (power x n * inv (power x p))

theorem splice (b x y z : G) : conjugate b (x * inv y) * (b*y*z) = b*x*z := by
  simp only [conjugate,assoc]
  rw [← assoc (inv b),linv,left,← assoc (inv y),linv,left]

theorem centered (p n : Nat) :
    shift M.l M.x p n * shift (M.l * power M.x p * M.c) M.y p n *
    M.eval p = M.eval n := by
  rw [assoc,shift,shift,eval,eval,splice]
  simpa only [assoc] using
    splice M.l (power M.x n) (power M.x p) (M.c * power M.y n * M.r)

theorem conjugate_mul (b x y : G) :
    conjugate b x * conjugate b y = conjugate b (x*y) := by
  simp only [conjugate,assoc]
  rw [← assoc (inv b),linv,left]

theorem power_swap (x : G) (m n : Nat) : power x m * power x n = power x n * power x m := by
  rw [← power_add,← power_add,Nat.add_comm]

theorem shift_swap (b x : G) (p m n : Nat) :
    shift b x p m * shift b x p n = shift b x p n * shift b x p m := by
  rw [shift,shift,conjugate_mul,conjugate_mul]
  apply congrArg
  apply quotient_swap
  · exact (quotient_swap (power_swap x n m) (power_swap x p m)).symm
  · exact (quotient_swap (power_swap x n p) rfl).symm

def splitAt (T : Table I G) (p : Nat) (address : I → Nat) : Split T where
  a i := shift M.l M.x p (address i)
  b i := shift (M.l * power M.x p * M.c) M.y p (address i)
  aa _ _ := shift_swap _ _ _ _ _
  bb _ _ := shift_swap _ _ _ _ _

theorem fitAt {T : Table I G} {p : Nat} (home : M.eval p = 1)
    {address : I → Nat} {i : I} (hit : M.eval (address i) = T.val i) :
    (M.splitAt T p address).Fits i := by
  unfold Split.Fits
  simpa only [splitAt,home,right,hit] using (M.centered p (address i)).symm

theorem derived_abelian (T : Table I G) (p : Nat) (home : M.eval p = 1)
    (address : I → Nat) (hits : ∀ i, M.eval (address i) = T.val i)
    {x y : G} (h : Derived T x) (k : Derived T y) : x*y = y*x :=
  metabelian (M.splitAt T p address) (fun i => M.fitAt home (hits i)) h k

variable {A : Type}

/-- Both reading directions, fixed outside words u,w, repeated block v. -/
theorem contextual (a b : Scan A G) (l c r : G) (u v w : List A) :
    ∃ M : Two G, ∀ n, M.eval n =
      l * a.read (u ++ copies v n ++ w) * c * b.read (u ++ copies v n ++ w) * r := by
  obtain ⟨j,k,h⟩ := frame a u v w
  obtain ⟨f,g,q⟩ := frame b u v w
  refine ⟨⟨l*j,a.read v,k*c*f,b.read v,g*r⟩,?_⟩
  intro n
  simp only [eval,h,q,assoc]

end Two

/-- The two even permutations from the certificate in power_simple.md. -/
inductive Slot | zero | one | two | three | four
  deriving DecidableEq

def cycle5 : Slot → Slot
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .four
  | .four => .zero

def cycle3 : Slot → Slot
  | .zero => .four
  | .one => .one
  | .two => .zero
  | .three => .three
  | .four => .two

/-- A product table faithfully labelled by transformations on five slots.
    The h,k labels generate the example. The proof needs no enumeration. -/
structure Five (T : Table I G) where
  e : I
  h : I
  k : I
  view : I → Slot → Slot
  mul : ∀ i j x, view (T.pair i j) x = view i (view j x)
  same : ∀ i j, view i = view j ↔ T.val i = T.val j
  neutral : T.val e = 1
  ee : ∀ x, view e x = x
  hh : ∀ x, view h x = cycle5 x
  kk : ∀ x, view k x = cycle3 x

namespace Five
variable {T : Table I G} (P : Five T)

def h4 := T.pair (T.pair P.h P.h) (T.pair P.h P.h)
def k2 := T.pair P.k P.k

theorem h_inv : T.val P.h4 = inv (T.val P.h) := by
  apply inv_uni
  rw [← T.mul,← P.neutral]
  apply (P.same _ _).mp
  funext x
  simp only [h4,P.mul,P.hh,P.ee]
  cases x <;> rfl

theorem k_inv : T.val P.k2 = inv (T.val P.k) := by
  apply inv_uni
  rw [← T.mul,← P.neutral]
  apply (P.same _ _).mp
  funext x
  simp only [k2,P.mul,P.kk,P.ee]
  cases x <;> rfl

def hk := T.pair P.h P.k
def first := T.pair (T.pair P.k2 P.h4) (T.pair P.k P.h)
def second := T.pair (T.pair P.hk P.k2) (T.pair P.hk P.k)

theorem hk_inv : inv (T.val P.hk) = T.val P.hk := by
  symm
  apply inv_uni
  rw [← T.mul,← P.neutral]
  apply (P.same _ _).mp
  funext x
  simp only [hk,P.mul,P.hh,P.kk,P.ee]
  cases x <;> rfl

theorem first_val : T.val P.first = comm (T.val P.h) (T.val P.k) := by
  simp only [first,T.mul,P.k_inv,P.h_inv,comm,inv_mul]

theorem second_val : T.val P.second = comm (T.val P.k) (T.val P.hk) := by
  rw [second,T.mul,T.mul,T.mul,P.k_inv,comm,inv_mul,P.hk_inv]

/-- The commutator products act differently already on slot zero. -/
theorem witness :
    P.view (T.pair P.first P.second) .zero = .three ∧
    P.view (T.pair P.second P.first) .zero = .one := by
  simp only [first,second,k2,h4,hk,P.mul,P.hh,P.kk]
  exact ⟨rfl,rfl⟩

theorem noncommuting :
    comm (T.val P.h) (T.val P.k) * comm (T.val P.k) (T.val P.hk) ≠
    comm (T.val P.k) (T.val P.hk) * comm (T.val P.h) (T.val P.k) := by
  intro eq
  rw [← P.first_val,← P.second_val,← T.mul,← T.mul] at eq
  have bad := congrFun ((P.same _ _).mpr eq) .zero
  rw [P.witness.1,P.witness.2] at bad
  cases bad

def targets : List I :=
  P.e :: (Split.patch T P.h P.k P.k P.hk ++ Split.patch T P.k P.hk P.h P.k)

include P in
theorem no_local (L : Split T) (hit : ∀ i, i ∈ P.targets → L.Fits i) : False := by
  apply P.noncommuting
  apply L.local_obstruction
  · intro i h
    apply hit
    simp [targets,h]
  · intro i h
    apply hit
    simp [targets,h]

theorem no_patch (M : Two G) (address : I → Nat) :
    ¬ ∀ i, i ∈ P.targets → M.eval (address i) = T.val i := by
  intro hits
  have home := (hits P.e (by simp [targets])).trans P.neutral
  exact P.no_local (M.splitAt T (address P.e) address)
    (fun i hi => M.fitAt home (hits i hi))

include P in
theorem no_two (M : Two G) (address : I → Nat) :
    ¬ ∀ i, M.eval (address i) = T.val i := fun hits =>
  P.no_patch M address (fun i _ => hits i)

theorem no_contextual {A : Type} (a b : Scan A G) (l c r : G) (u v w : List A)
    (address : I → Nat) :
    ¬ ∀ i, i ∈ P.targets → l * a.read (u ++ copies v (address i) ++ w) * c *
      b.read (u ++ copies v (address i) ++ w) * r = T.val i := by
  intro hits
  obtain ⟨M,hM⟩ := Two.contextual a b l c r u v w
  exact P.no_patch M address (fun i hi => (hM _).trans (hits i hi))

def signature (i : I) :=
  [P.view i .zero,P.view i .one,P.view i .two,P.view i .three,P.view i .four]

theorem signature_iff (i j : I) : P.signature i = P.signature j ↔ T.val i = T.val j := by
  rw [← P.same]
  constructor
  · intro h
    simp only [signature,List.cons.injEq,and_true] at h
    funext x
    cases x
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · intro h
    simp only [signature,h]

def twelve : List I :=
  let kh := T.pair P.k P.h
  [P.e, P.h, P.k, P.hk, kh, T.pair kh P.k, T.pair P.hk P.k, T.pair P.h P.hk,
   P.k2, T.pair kh P.hk, T.pair kh P.k2, T.pair (T.pair P.hk P.k) P.h]

theorem exact_count : P.twelve.length = 12 ∧ (P.twelve.map P.signature).Nodup := by
  constructor
  · rfl
  simp only [twelve,k2,hk,List.map_cons,List.map_nil,signature,P.mul,P.ee,P.hh,P.kk]
  decide

theorem exact_values : (P.twelve.map T.val).Nodup := by
  have transfer : ∀ l : List I, (l.map P.signature).Nodup → (l.map T.val).Nodup := by
    intro l
    induction l with
    | nil => exact fun _ => List.nodup_nil
    | cons i l ih =>
      intro h
      rw [List.map_cons,List.nodup_cons] at h ⊢
      refine ⟨?_,ih h.2⟩
      intro bad
      obtain ⟨j,hj,e⟩ := List.mem_map.mp bad
      exact h.1 (List.mem_map.mpr ⟨j,hj,(P.signature_iff j i).mpr e⟩)
  exact transfer _ P.exact_count.2

theorem enough (i : I) (hi : i ∈ P.targets) :
    ∃ j, j ∈ P.twelve ∧ T.val j = T.val i := by
  have subset : ∀ s ∈ P.targets.map P.signature, s ∈ P.twelve.map P.signature := by
    simp only [targets,Split.patch,Split.rows,twelve,k2,hk,List.bind_cons,List.bind_nil,
      List.cons_append,List.nil_append,List.map_cons,List.map_nil,signature,P.mul,P.ee,P.hh,P.kk]
    decide
  have h := subset (P.signature i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
  exact ⟨j,hj,(P.signature_iff j i).mp eq⟩

include P in
/-- Choose only finitely many addresses. Equality of slot signatures is
    decidable, even if the ambient group has undecidable word problem. -/
theorem simultaneous (M : Two G) (l : List I)
    (hits : ∀ i, i ∈ l → ∃ n, M.eval n = T.val i) :
    ∃ address : I → Nat, ∀ i, i ∈ l → M.eval (address i) = T.val i := by
  induction l with
  | nil => exact ⟨fun _ => 0,fun i hi => by cases hi⟩
  | cons i l ih =>
    obtain ⟨n,hn⟩ := hits i (by simp)
    obtain ⟨f,hf⟩ := ih (fun j hj => hits j (by simp [hj]))
    refine ⟨fun j => if P.signature i = P.signature j then n else f j, ?_⟩
    intro j hj
    dsimp only
    split
    · next eq => exact hn.trans ((P.signature_iff i j).mp eq)
    · next ne =>
        rcases List.mem_cons.mp hj with h|h
        · exact False.elim (ne (congrArg P.signature h.symm))
        · exact hf j h

/-- It suffices to demand these twelve outputs, at any chosen addresses. -/
theorem no_twelve (M : Two G) :
    ¬ ∀ i, i ∈ P.twelve → ∃ n, M.eval n = T.val i := by
  intro hits
  have all : ∀ i, i ∈ P.targets → ∃ n, M.eval n = T.val i := by
    intro i hi
    obtain ⟨j,hj,e⟩ := P.enough i hi
    obtain ⟨n,h⟩ := hits j hj
    exact ⟨n,h.trans e⟩
  obtain ⟨f,hf⟩ := P.simultaneous M P.targets all
  exact P.no_patch M f hf

theorem contextual_twelve {A : Type} (a b : Scan A G) (l c r : G) (u v w : List A) :
    ¬ ∀ i, i ∈ P.twelve → ∃ n, l * a.read (u ++ copies v n ++ w) * c *
      b.read (u ++ copies v n ++ w) * r = T.val i := by
  intro hits
  obtain ⟨M,hM⟩ := Two.contextual a b l c r u v w
  apply P.no_twelve M
  intro i hi
  obtain ⟨n,h⟩ := hits i hi
  exact ⟨n,(hM n).trans h⟩

end Five
end PowerClosure
