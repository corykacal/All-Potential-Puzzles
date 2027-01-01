/-!
Prepend ThreePass.lean and TriangleWords.lean, in that order.
We check the star graph inequalities in thirds, including the converse for
this fixed weight assignment. The embedding, relative asphericity and
finite subgroup statements invoke external theorems in power_conjugates.md.
-/
namespace PowerWeights
open ThreePass ThreePass.Group
open TriangleWords (pow pow_zero pow_one pow_add pow_neg inv_inv inv_product
  inv_only Bases F D defect)

variable {I G : Type} [Group G]

inductive Var | a | b | c | d deriving DecidableEq

def afterVar : Var → Var
  | .a => .b
  | .b => .c
  | .c => .d
  | .d => .a

/-- The corner u g v has a forward edge from v to the formal inverse of u.
    Positive traversal (true) reads the coefficient g, so runs backwards. -/
def node (u : Var) (pos : Bool) : Var × Bool :=
  if pos then (u,true) else (afterVar u,false)

theorem star_step (u v : Var) (r s : Bool) :
    node u (!r) = node v s ↔ u = v ∧ (!r) = s := by
  cases r <;> cases s <;> cases u <;> cases v <;> decide

def finishAt (r : Bool) : List I → Bool
  | [] => r
  | _::l => finishAt (!r) l

theorem star_closed (u : Var) (r : Bool) (l : List I) :
    node u (finishAt r l) = node u r ↔ l.length % 2 = 0 := by
  have par (xs : List I) (s : Bool) :
      finishAt s xs = if xs.length % 2 = 0 then s else !s := by
    induction xs generalizing s with
    | nil => rfl
    | cons x xs ih =>
      rw [finishAt,ih,List.length_cons]
      split <;> split <;> first | rfl | omega | simp
  rw [par]
  split
  · simp_all
  · cases r <;> simp_all [node]

def trace (p : I → G) (r : Bool) : List I → G
  | [] => 1
  | i :: l => (if r then p i else inv (p i)) * trace p (!r) l

def successive (i : I) : List I → Prop
  | [] => True
  | j::l => i ≠ j ∧ successive j l

def Reduced : List I → Prop
  | [] => False
  | i::l => successive i (l ++ [i])

/-- Distinct labels and uniqueness of nontrivial ordered right quotients.
    No assumption of commutativity is needed here. -/
def Sidon (p : I → G) : Prop :=
  (∀ i j, p i = p j → i = j) ∧
  ∀ i j k m, i ≠ j → p i * inv (p j) = p k * inv (p m) → i = k ∧ j = m

def Light (p : I → G) : Prop :=
  ∀ (r : Bool) (l : List I), l.length % 2 = 0 → Reduced l →
    trace p r l = 1 → 6 ≤ l.length

theorem quotient_one (x y : G) : x * inv y = 1 ↔ x = y := by
  constructor
  · intro h
    exact cancel_right (h.trans (rinv y).symm)
  · rintro rfl
    exact rinv x

theorem two (p : I → G) (r : Bool) (i j : I) : trace p r [i,j] = 1 ↔ p i = p j := by
  cases r
  · simp only [trace,Bool.not_false,Bool.not_true,if_true,if_false,
      Bool.false_eq_true,right]
    constructor
    · intro h
      exact cancel_left ((linv _).trans h.symm)
    · intro h
      rw [h,linv]
  · simp [trace,right,quotient_one]

theorem four (p : I → G) (i j k m : I) :
    trace p true [i,j,k,m] = 1 ↔ p i * inv (p j) = p m * inv (p k) := by
  rw [← quotient_one (p i * inv (p j)) (p m * inv (p k)),inv_product,inv_inv]
  simp [trace,right,assoc]

theorem four_reverse (p : I → G) (i j k m : I) :
    trace p false [i,j,k,m] = 1 ↔ p j * inv (p k) = p i * inv (p m) := by
  simp only [trace,Bool.not_false,Bool.not_true,if_true,if_false,
    Bool.false_eq_true,right]
  constructor
  · intro h
    have e := cancel_left (h.trans (linv _).symm)
    rw [← assoc] at e
    rw [← e,assoc,rinv,right]
  · intro h
    rw [← assoc (p j),h,assoc (p i),linv,right,linv]

theorem light_iff (p : I → G) : Light p ↔ Sidon p := by
  constructor
  · intro h
    have inj (i j : I) (e : p i = p j) : i = j := by
      apply Classical.byContradiction
      intro neq
      have bad := h true [i,j] (by simp) (by simp [Reduced,successive,neq,Ne.symm neq])
        ((two p true i j).mpr e)
      exact absurd bad (by simp)
    refine ⟨inj,?_⟩
    intro i j k m ij e
    by_cases ik : i = k
    · subst k
      have eq := congrArg inv (cancel_left e)
      rw [inv_inv,inv_inv] at eq
      exact ⟨rfl,inj _ _ eq⟩
    by_cases jm : j = m
    · subst m
      exact ⟨inj _ _ (cancel_right e),rfl⟩
    have mk : m ≠ k := by
      intro eq
      subst m
      exact ij (inj _ _ ((quotient_one _ _).mp (e.trans (rinv _))))
    have bad := h true [i,j,m,k] (by simp)
      (by simp [Reduced,successive,ij,jm,mk,Ne.symm ik]) ((four p i j m k).mpr e)
    exact absurd bad (by simp)
  · rintro ⟨inj,diffs⟩ r l closed red label
    match l with
    | [] => exact False.elim red
    | [_] | [_,_,_] | [_,_,_,_,_] => exact absurd closed (by simp)
    | [i,j] => exact False.elim (red.1 (inj _ _ ((two p r i j).mp label)))
    | [i,j,k,m] =>
      cases r
      · have e := diffs j k i m red.2.1 ((four_reverse _ _ _ _ _).mp label)
        exact False.elim (red.2.2.1 e.2)
      · have e := diffs i j m k red.1 ((four _ _ _ _ _).mp label)
        exact False.elim (red.2.1 e.2)
    | _::_::_::_::_::_::_ => simp only [List.length_cons]; omega

structure Slots (I G : Type) where
  p : I → G
  q : I → G
  s : I → G
  h : I → G

def coeff (w : Slots I G) : Var → I → G
  | .a => w.p
  | .b => w.q
  | .c => w.s
  | .d => fun i => inv (w.h i)

def relator (w : Slots I G) (i : I) : List (Var × G) :=
  [Var.a,.b,.c,.d].map fun u => (u,coeff w u i)

def weight : Var → Nat
  | .d => 3
  | _ => 1

theorem linear (w : Slots I G) (i : I) :
    (relator w i).length = 4 ∧
    ((relator w i).map Prod.fst).Nodup ∧
    (∀ u, u ∈ (relator w i).map Prod.fst) := by
  change [Var.a,.b,.c,.d].length = 4 ∧ [Var.a,.b,.c,.d].Nodup ∧
    ∀ u, u ∈ [Var.a,.b,.c,.d]
  exact ⟨rfl,by decide,fun u => by cases u <;> decide⟩

theorem weight_range (u : Var) : 1 ≤ weight u ∧ weight u ≤ 3 := by
  cases u <;> decide

theorem relator_weight (w : Slots I G) (i : I) :
    ((relator w i).map fun z => 3 - weight z.1).foldl Nat.add 0 = 6 := rfl

def WalkBound (w : Slots I G) : Prop :=
  ∀ u r (l : List I), node u (finishAt r l) = node u r → Reduced l →
    trace (coeff w u) r l = 1 → 6 ≤ l.length * weight u

theorem weight_iff (w : Slots I G) :
    WalkBound w ↔ Sidon w.p ∧ Sidon w.q ∧ Sidon w.s := by
  constructor
  · intro h
    have light (u : Var) (low : weight u = 1) : Light (coeff w u) := by
      intro r l cl red lab
      simpa only [low,Nat.mul_one] using h u r l ((star_closed _ _ _).mpr cl) red lab
    exact ⟨(light_iff _).mp (light .a rfl),(light_iff _).mp (light .b rfl),
      (light_iff _).mp (light .c rfl)⟩
  · rintro ⟨hp,hq,hs⟩ u r l cl red lab
    have even := (star_closed _ _ _).mp cl
    cases u with
    | a => simpa only [weight,Nat.mul_one] using (light_iff _).mpr hp r l even red lab
    | b => simpa only [weight,Nat.mul_one] using (light_iff _).mpr hq r l even red lab
    | c => simpa only [weight,Nat.mul_one] using (light_iff _).mpr hs r l even red lab
    | d =>
      cases l with
      | nil => exact False.elim red
      | cons i l =>
        simp only [weight,List.length_cons] at *
        omega

def single (T : G) (e : I → Int) (h : I → G) : Slots I G :=
  ⟨fun i => pow T (e i),fun i => pow T (e i),fun i => pow T (e i),h⟩

def CodeSidon {C : Type} (code : Int → C) (e : I → Int) : Prop :=
  (∀ i j, code (e i) = code (e j) → i = j) ∧
  ∀ i j k m, i ≠ j → code (e i - e j) = code (e k - e m) → i = k ∧ j = m

theorem power_difference (T : G) (i j : Int) :
    pow T i * inv (pow T j) = pow T (i-j) := by
  rw [← pow_neg,← pow_add,show i + - j = i-j by omega]

/-- Take code to be the identity or reduction modulo the exact order. -/
theorem single_iff {C : Type} (code : Int → C) (T : G)
    (order : ∀ i j, pow T i = pow T j ↔ code i = code j) (e : I → Int) (h : I → G) :
    WalkBound (single T e h) ↔ CodeSidon code e := by
  rw [weight_iff]
  simp only [single,Sidon,power_difference,order,CodeSidon,and_self]

theorem relator_distinct (w : Slots I G) (h : WalkBound w) (i j : I)
    (same : relator w i = relator w j) : i = j := by
  apply ((weight_iff _).mp h).1.1
  simp only [relator,List.map,List.cons.injEq,Prod.mk.injEq] at same
  exact same.1.2

inductive Mark | zero | one | three deriving DecidableEq

def address : Mark → Int
  | .zero => 0
  | .one => 1
  | .three => 3

theorem seven : CodeSidon (fun z => z % 7) address := by
  constructor
  · intro i j
    cases i <;> cases j <;> decide
  · intro i j k m
    cases i <;> cases j <;> cases k <;> cases m <;> decide

/-! Algebra inside any solution group. -/

def W (a b c d T : G) (t : Int) := a * pow T t * b * pow T t * c * pow T t * d

def bases (a b c T : G) : Bases G :=
  ⟨conjugate a T,conjugate (a*b) T,conjugate (a*b*c) T⟩

theorem move_int (c T : G) (t : Int) :
    c * pow T t = pow (conjugate c T) t * c := by
  cases t with
  | ofNat n => exact move c T n
  | negSucc n =>
    change c * inv (power T (n+1)) = inv (power (conjugate c T) (n+1)) * c
    apply cancel_left (z := power (conjugate c T) (n+1))
    rw [← assoc,← move,assoc,rinv,right,← assoc,rinv,left]

theorem normalize (a b c d T : G) (t : Int) :
    W a b c d T t = F (bases a b c T) t * (a*b*c*d) := by
  rw [W,move_int a,assoc _ a b,assoc _ (a*b) (pow T t),move_int (a*b),
    ← assoc _ _ (a*b),assoc _ _ c,assoc _ _ (pow T t),move_int (a*b*c)]
  simp only [assoc,F,bases]

theorem conjugates {a b c d T : G} (zero : W a b c d T 0 = 1) (t : Int) :
    W a b c d T t = F (bases a b c T) t := by
  simp only [W,pow_zero,right] at zero
  rw [normalize,zero,right]

theorem at_one {a b c d T : G} (zero : W a b c d T 0 = 1)
    (one : W a b c d T 1 = 1) :
    conjugate (a*b*c) T = inv (conjugate a T * conjugate (a*b) T) := by
  rw [conjugates zero,F,pow_one,pow_one,pow_one] at one
  exact inv_only one

theorem realizes {a b c d T : G} (zero : W a b c d T 0 = 1)
    (one : W a b c d T 1 = 1) (t : Int) :
    W a b c d T t = D (bases a b c T) t := by
  rw [conjugates zero] at one ⊢
  exact defect _ one t

theorem relations {a b c d T : G} {e : I → Int} {h : I → G}
    (i₀ i₁ : I) (e₀ : e i₀ = 0) (e₁ : e i₁ = 1) (h₀ : h i₀ = 1) (h₁ : h i₁ = 1)
    (rel : ∀ i, W a b c d T (e i) * inv (h i) = 1) :
    (∀ t, W a b c d T t = D (bases a b c T) t) ∧
    (∀ i, D (bases a b c T) (e i) = h i) := by
  have at_i (i : I) := (quotient_one _ _).mp (rel i)
  have zero := at_i i₀
  have one := at_i i₁
  rw [e₀,h₀] at zero
  rw [e₁,h₁] at one
  exact ⟨realizes zero one,fun i => (realizes zero one _).symm.trans (at_i i)⟩

/-! Compare the compressed bundle test with lists of arbitrary oriented
star edges. A triple records the corner, orientation and relator index.
For a path every step remains in one bundle with alternating orientations,
so an immediate reversal is exactly equality of successive indices. -/

abbrev Edge (I : Type) := Var × Bool × I

def path (x y : Var × Bool) : List (Edge I) → Prop
  | [] => x = y
  | (u,r,_) :: l => x = node u r ∧ path (node u (!r)) y l

def expand (u : Var) (r : Bool) : List I → List (Edge I)
  | [] => []
  | i :: l => (u,r,i) :: expand u (!r) l

def product (w : Slots I G) : List (Edge I) → G
  | [] => 1
  | (u,r,i) :: l => (if r then coeff w u i else inv (coeff w u i)) * product w l

def charge : List (Edge I) → Nat
  | [] => 0
  | (u,_,_) :: l => weight u + charge l

theorem vertex (x : Var × Bool) : ∃ u r, x = node u r := by
  rcases x with ⟨u,r⟩
  cases r
  · cases u with
    | a => exact ⟨.d,false,rfl⟩
    | b => exact ⟨.a,false,rfl⟩
    | c => exact ⟨.b,false,rfl⟩
    | d => exact ⟨.c,false,rfl⟩
  · exact ⟨u,true,rfl⟩

theorem compress (u : Var) (r : Bool) (y : Var × Bool) (es : List (Edge I)) :
    path (node u r) y es ↔ ∃ l, es = expand u r l ∧ node u (finishAt r l) = y := by
  constructor
  · induction es generalizing u r with
    | nil => exact fun h => ⟨[],rfl,h⟩
    | cons e es ih =>
      rcases e with ⟨v,s,i⟩
      rintro ⟨matchNode,rest⟩
      have same : u = v ∧ r = s := by
        simpa only [Bool.not_not] using
          (star_step u v (!r) s).mp (by simpa only [Bool.not_not] using matchNode)
      rcases same with ⟨rfl,rfl⟩
      obtain ⟨l,rfl,finish⟩ := ih u (!r) rest
      exact ⟨i::l,rfl,finish⟩
  · rintro ⟨l,rfl,finish⟩
    induction l generalizing r with
    | nil => exact finish
    | cons i l ih => exact ⟨rfl,ih (!r) finish⟩

theorem expand_index (u : Var) (r : Bool) (l : List I) :
    (expand u r l).map (fun z => z.2.2) = l := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih => simp only [expand,List.map,ih]

theorem expand_product (w : Slots I G) (u : Var) (r : Bool) (l : List I) :
    product w (expand u r l) = trace (coeff w u) r l := by
  induction l generalizing r with
  | nil => rfl
  | cons i l ih => simp only [expand,product,trace,ih]

theorem expand_charge (u : Var) (r : Bool) (l : List I) :
    charge (expand u r l) = l.length * weight u := by
  induction l generalizing r with
  | nil => simp [expand,charge]
  | cons i l ih =>
    simp only [expand,charge,ih,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]

def StarBound (w : Slots I G) : Prop :=
  ∀ x (es : List (Edge I)), path x x es → Reduced (es.map fun z => z.2.2) →
    product w es = 1 → 6 ≤ charge es

theorem bundle_test (w : Slots I G) : StarBound w ↔ WalkBound w := by
  constructor
  · intro test u r l cl red label
    have loop := (compress u r _ _).mpr ⟨l,rfl,cl⟩
    rw [← expand_charge u r]
    apply test _ _ loop
    · rw [expand_index]
      exact red
    · rw [expand_product]
      exact label
  · intro test x es loop red label
    obtain ⟨u,r,rfl⟩ := vertex x
    obtain ⟨l,rfl,cl⟩ := (compress _ _ _ _).mp loop
    rw [expand_index] at red
    rw [expand_product] at label
    rw [expand_charge]
    exact test _ _ _ cl red label

theorem star_iff {C : Type} (code : Int → C) (T : G)
    (order : ∀ i j, pow T i = pow T j ↔ code i = code j) (e : I → Int) (h : I → G) :
    StarBound (single T e h) ↔ CodeSidon code e :=
  (bundle_test _).trans (single_iff code T order e h)

/-- Evaluation of the alternating variable-coefficient list. -/
def readRelator (vars : Var → G) : List (Var × G) → G
  | [] => 1
  | (u,g) :: l => vars u * g * readRelator vars l

theorem read_single (vars : Var → G) (T : G) (e : I → Int) (h : I → G) (i : I) :
    readRelator vars (relator (single T e h) i) =
      W (vars .a) (vars .b) (vars .c) (vars .d) T (e i) * inv (h i) := by
  simp only [relator,single,List.map,coeff,readRelator,right,W,assoc]

/-! Finite certificate in the paper. Rows are functions on eight positions.
    Read the rightmost factor first. -/

abbrev Row := Fin 8 → Fin 8

def row (v0 v1 v2 v3 v4 v5 v6 v7 : Fin 8) (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | 5 => v5
  | 6 => v6
  | _ => v7

def tRow := row 0 2 5 6 7 3 4 1
def aRow := row 7 0 1 3 5 2 4 6
def bRow := row 7 1 2 0 6 3 4 5
def cRow := row 6 1 0 5 2 3 4 7
def dRow := row 1 4 7 3 6 0 2 5

def repeatRow (f : Row) : Nat → Row
  | 0 => id
  | n+1 => fun i => repeatRow f n (f i)

def scan (n : Nat) (i : Fin 8) :=
  let s := repeatRow tRow n
  aRow (s (bRow (s (cRow (s (dRow i))))))

theorem permutations : ∀ f ∈ [tRow,aRow,bRow,cRow,dRow],
    ∃ g : Row, ∀ i, g (f i) = i ∧ f (g i) = i := by
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact ⟨row 0 7 1 5 6 2 3 4,by decide⟩
  · exact ⟨row 1 2 5 3 6 4 7 0,by decide⟩
  · exact ⟨row 3 1 2 5 6 7 4 0,by decide⟩
  · exact ⟨row 2 1 4 5 6 3 0 7,by decide⟩
  · exact ⟨row 5 0 6 3 1 7 4 2,by decide⟩

theorem counter_relations : (∀ i, repeatRow tRow 7 i = i) ∧
    (∀ i, scan 0 i = i) ∧ (∀ i, scan 1 i = i) ∧ (∀ i, scan 3 i = tRow i) := by decide

def HasOrder (f : Row) (n : Nat) : Prop :=
  0 < n ∧ (∀ i, repeatRow f n i = i) ∧
  ∀ m : Fin n, m.val ≠ 0 → ¬ ∀ i, repeatRow f m.val i = i

set_option maxRecDepth 6144 in
set_option maxHeartbeats 700000 in
theorem counter_orders : HasOrder (scan 0) 1 ∧ HasOrder (scan 1) 1 ∧
    HasOrder (scan 2) 6 ∧ HasOrder (scan 3) 7 ∧ HasOrder (scan 4) 5 ∧
    HasOrder (scan 5) 6 ∧ HasOrder (scan 6) 6 := by
  unfold HasOrder
  repeat' first | apply And.intro | decide

set_option maxRecDepth 6144 in
/-- In every residue where the paper predicts infinite order, even one
    counter in position 1 rules out order dividing seven. -/
theorem seventh_move (n : Nat) (key : n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6) :
    repeatRow (scan n) 7 1 ≠ 1 := by
  rcases key with rfl|rfl|rfl|rfl <;> decide

theorem period {T : G} (torsion : pow T 7 = 1) (t : Int) :
    pow T t = pow T (t % 7) := by
  have nat (n : Nat) : pow T (7*(n : Int)) = 1 := by
    induction n with
    | zero => simp [pow_zero]
    | succ n ih =>
      rw [show 7*(n.succ : Int) = 7*(n : Int)+7 by omega,pow_add,ih,torsion,left]
  have mult (k : Int) : pow T (7*k) = 1 := by
    cases k with
    | ofNat n => exact nat n
    | negSucc n =>
      rw [Int.negSucc_eq,show 7*(-((n:Int)+1)) = -(7*((n+1 : Nat) : Int)) by omega,pow_neg,nat,
        TriangleWords.inv_one]
  have eq : t = 7*(t/7)+t%7 := by omega
  exact (congrArg (pow T) eq).trans (by rw [pow_add,mult,left])

structure Action (G : Type) [Group G] where
  act : G → Row
  one : ∀ i, act 1 i = i
  mul : ∀ g h i, act (g*h) i = act g (act h i)

theorem act_power (A : Action G) (g : G) (n : Nat) (i : Fin 8) :
    A.act (power g n) i = repeatRow (A.act g) n i := by
  induction n generalizing i with
  | zero => exact A.one i
  | succ n ih => rw [power,A.mul,ih]; rfl

theorem act_scan (A : Action G) {a b c d T : G}
    (ha : A.act a = aRow) (hb : A.act b = bRow)
    (hc : A.act c = cRow) (hd : A.act d = dRow) (ht : A.act T = tRow) (n : Nat) :
    A.act (W a b c d T (n : Int)) = scan n := by
  funext i
  have he (j : Fin 8) : A.act (pow T (n : Int)) j = repeatRow tRow n j := by
    rw [← ht]
    exact act_power A T n j
  simp only [W,A.mul,he,ha,hb,hc,hd,scan]

/-- Conditional transfer to the presented group. The finite-subgroup
    theorem supplies the torsion restriction, and the universal property of
    the presentation supplies the counter action. Both are external. -/
theorem infinite_order (A : Action G) {a b c d T : G}
    (ha : A.act a = aRow) (hb : A.act b = bRow)
    (hc : A.act c = cRow) (hd : A.act d = dRow) (ht : A.act T = tRow)
    (ord : pow T 7 = 1)
    (torsion : ∀ (g : G) (m : Nat), 0 < m → power g m = 1 → power g 7 = 1)
    (t : Int) (key : t%7 = 2 ∨ t%7 = 4 ∨ t%7 = 5 ∨ t%7 = 6)
    (m : Nat) (positive : 0 < m) : power (W a b c d T t) m ≠ 1 := by
  intro eq
  have sevenEq := torsion _ _ positive eq
  let n := (t%7).toNat
  have residue : t%7 = (n : Int) :=
    (Int.toNat_of_nonneg (Int.emod_nonneg t (by decide : (7:Int) ≠ 0))).symm
  have reduced : W a b c d T t = W a b c d T (n : Int) := by
    simp only [W,period ord t,residue]
  have test := act_power A (W a b c d T t) 7 1
  rw [sevenEq,A.one,reduced,act_scan A ha hb hc hd ht] at test
  exact seventh_move n (by omega) test.symm

end PowerWeights
