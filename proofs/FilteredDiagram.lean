prelude
import Init

/-!
Filtered diagrams of preorders, with a finite-chain price certificate.
Only the combinatorial statements and natural-number arithmetic are
formalized. A point of a fiber can represent a nonempty face. The order
complex, real barycentric interpretation and physical implementation
are external. Prices and weights are naturals. Rational input is handled
by first clearing denominators (prices together with their thresholds).
The strict squares concern the complete-grade subposets. Price trimming
is nested and levelwise, with no assertion of strict naturality of trims.
-/

namespace FilteredDiagram

universe u v w

structure Order (A : Type u) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

def Monotone {A : Type u} {B : Type v} (X : Order A) (Y : Order B)
    (f : A → B) : Prop := ∀ {a b}, X.le a b → Y.le (f a) (f b)

def Antisymmetric {A : Type u} (X : Order A) : Prop :=
  ∀ {a b}, X.le a b → X.le b a → a = b

structure Diagram (P : Type u) (K : P → Type v) where
  base : Order P
  fiber : ∀ p, Order (K p)
  send : {p q : P} → base.le p q → K p → K q
  mono : ∀ {p q} (h : base.le p q), Monotone (fiber p) (fiber q) (send h)
  self : ∀ {p} (x : K p), send (base.refl p) x = x
  comp : ∀ {p q r} (h : base.le p q) (g : base.le q r) (x : K p),
    send g (send h x) = send (base.trans h g) x

variable {P : Type u} {K : P → Type v}

structure Node (K : P → Type v) where
  grade : P
  val : K grade

namespace Diagram

variable (D : Diagram P K) {b c d : P}

/-- Existence of a grade inequality together with the pushed-forward
    comparison in the target fiber. Proof irrelevance identifies all
    proofs of the same grade inequality. -/
def relates (x y : Node K) : Prop :=
  ∃ h : D.base.le x.grade y.grade, (D.fiber y.grade).le (D.send h x.val) y.val

def total : Order (Node K) where
  le := D.relates
  refl := by
    intro x
    refine ⟨D.base.refl x.grade,?_⟩
    rw [D.self]
    exact (D.fiber _).refl _
  trans := by
    intro x y z xy yz
    obtain ⟨h,hxy⟩ := xy
    obtain ⟨g,hyz⟩ := yz
    refine ⟨D.base.trans h g,?_⟩
    rw [← D.comp]
    exact (D.fiber _).trans (D.mono g hxy) hyz

theorem total_antisymm (p : Antisymmetric D.base)
    (fib : ∀ a, Antisymmetric (D.fiber a)) : Antisymmetric D.total := by
  intro x y xy yx
  cases x with
  | mk a x =>
    cases y with
    | mk b y =>
      obtain ⟨h,f⟩ := xy
      obtain ⟨k,g⟩ := yx
      have e : a = b := p h k
      subst b
      change (D.fiber a).le (D.send (D.base.refl a) x) y at f
      change (D.fiber a).le (D.send (D.base.refl a) y) x at g
      rw [D.self] at f g
      rw [fib a f g]

def Below (b : P) := {x : Node K // D.base.le x.grade b}

def level (b : P) : Order (D.Below b) where
  le x y := D.total.le x.val y.val
  refl x := D.total.refl x.val
  trans h k := D.total.trans h k

def retract (b : P) (x : D.Below b) : K b := D.send x.property x.val.val

def sectionAt (b : P) (x : K b) : D.Below b := ⟨⟨b,x⟩,D.base.refl b⟩

def includeAt (h : D.base.le b c) (x : D.Below b) : D.Below c :=
  ⟨x.val,D.base.trans x.property h⟩

theorem include_mono (h : D.base.le b c) :
    Monotone (D.level b) (D.level c) (D.includeAt h) := by
  intro x y xy
  exact xy

theorem include_self (x : D.Below b) :
    D.includeAt (D.base.refl b) x = x := rfl

theorem include_comp (h : D.base.le b c) (k : D.base.le c d)
    (x : D.Below b) :
    D.includeAt k (D.includeAt h x) = D.includeAt (D.base.trans h k) x := rfl

theorem retract_mono (b : P) :
    Monotone (D.level b) (D.fiber b) (D.retract b) := by
  intro x y xy
  obtain ⟨h,f⟩ := xy
  have step := D.mono y.property f
  rw [D.comp] at step
  exact step

theorem section_mono (b : P) :
    Monotone (D.fiber b) (D.level b) (D.sectionAt b) := by
  intro x y xy
  refine ⟨D.base.refl b,?_⟩
  change (D.fiber b).le (D.send (D.base.refl b) x) y
  rw [D.self]
  exact xy

theorem retract_section (x : K b) :
    D.retract b (D.sectionAt b x) = x := D.self x

theorem expansion (x : D.Below b) :
    (D.level b).le x (D.sectionAt b (D.retract b x)) :=
  ⟨x.property,(D.fiber b).refl _⟩

theorem natural (h : D.base.le b c) (x : D.Below b) :
    D.retract c (D.includeAt h x) = D.send h (D.retract b x) :=
  (D.comp x.property h x.val.val).symm

theorem natural_map (h : D.base.le b c) :
    D.retract c ∘ D.includeAt h = D.send h ∘ D.retract b :=
  funext (D.natural h)

theorem section_comparison (h : D.base.le b c) (x : K b) :
    (D.level c).le (D.includeAt h (D.sectionAt b x)) (D.sectionAt c (D.send h x)) :=
  ⟨h,(D.fiber c).refl _⟩

/-- The retraction is left adjoint to its section. -/
theorem adjunction (x : D.Below b) (y : K b) :
    (D.fiber b).le (D.retract b x) y ↔ (D.level b).le x (D.sectionAt b y) := by
  constructor
  · exact fun h => ⟨x.property,h⟩
  · intro h
    obtain ⟨_,e⟩ := h
    exact e

def close (b : P) (x : D.Below b) := D.sectionAt b (D.retract b x)

theorem close_mono (b : P) :
    Monotone (D.level b) (D.level b) (D.close b) := by
  intro x y h
  exact D.section_mono b (D.retract_mono b h)

theorem close_twice (x : D.Below b) : D.close b (D.close b x) = D.close b x := by
  simp only [close,D.retract_section]

/-- The order-complex prism has a simplex at each cut. The pivot x is
    used once below and once above. Weak chains permit collapsed faces. -/
theorem prism {xs ys : List (D.Below b)} {x : D.Below b}
    (chain : (xs ++ x :: ys).Pairwise (D.level b).le) :
    (xs ++ x :: (x :: ys).map (D.close b)).Pairwise (D.level b).le := by
  obtain ⟨head,tail,cross⟩ := List.pairwise_append.mp chain
  refine List.pairwise_append.mpr ⟨head,?_,?_⟩
  · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mpr ?_⟩
    · intro z mem
      obtain ⟨q,m,rfl⟩ := List.mem_map.mp mem
      have step : (D.level b).le x q := by
        cases List.mem_cons.mp m with
        | inl eq => subst q; exact (D.level b).refl _
        | inr rest => exact (List.pairwise_cons.mp tail).1 q rest
      exact (D.level b).trans step (D.expansion q)
    · exact List.Pairwise.imp (fun h => D.close_mono b h) tail
  · intro a ha z hz
    cases List.mem_cons.mp hz with
    | inl eq => subst z; exact cross a ha x (by simp)
    | inr m =>
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
      exact (D.level b).trans (cross a ha q mq) (D.expansion q)

end Diagram

namespace Prices

variable {A : Type u} {J : Type v}
variable {weight : A → Nat} {cost : A → J → Nat} {b c : J → Nat}
variable {xs ys : List A}

def under (cost : A → J → Nat) (b : J → Nat) (x : A) : Prop :=
  ∀ j, cost x j ≤ b j

noncomputable def keep (cost : A → J → Nat) (b : J → Nat) (x : A) : Bool := by
  let _ := Classical.propDecidable
  exact decide (under cost b x)

noncomputable def trim (cost : A → J → Nat) (b : J → Nat) (xs : List A) :=
  xs.filter (keep cost b)

theorem mem_trim {x : A} :
    x ∈ trim cost b xs ↔ x ∈ xs ∧ under cost b x := by
  simp [trim,keep]

theorem trim_nested (h : ∀ j, b j ≤ c j) (xs : List A) :
    trim cost b (trim cost c xs) = trim cost b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases low : under cost b x
    · have higher : under cost c x := fun j => Nat.le_trans (low j) (h j)
      simp [trim,keep,low,higher] at ih ⊢
      exact ih
    · by_cases high : under cost c x <;> simp [trim,keep,low,high] at ih ⊢ <;> exact ih

def mass (weight : A → Nat) : List A → Nat
  | [] => 0
  | a :: xs => weight a + mass weight xs

def bill (weight : A → Nat) (cost : A → J → Nat) (j : J) : List A → Nat
  | [] => 0
  | a :: xs => weight a * cost a j + bill weight cost j xs

def Chain (cost : A → J → Nat) (xs : List A) :=
  xs.Pairwise (fun x y => ∀ j, cost x j ≤ cost y j)

def Affordable (weight : A → Nat) (cost : A → J → Nat) (b : J → Nat)
    (xs : List A) : Prop :=
  0 < mass weight xs ∧ ∀ j, bill weight cost j xs ≤ mass weight xs * b j

theorem lower_bill {j : J} {p : Nat} (low : ∀ x ∈ xs, p ≤ cost x j) :
    mass weight xs * p ≤ bill weight cost j xs := by
  induction xs with
  | nil => simp [mass,bill]
  | cons x xs ih =>
    rw [mass,bill,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (low x (by simp)))
      (ih (fun y hy => low y (List.mem_cons_of_mem _ hy)))

theorem upper_bill {j : J} {p : Nat} (high : ∀ x ∈ xs, cost x j ≤ p) :
    bill weight cost j xs ≤ mass weight xs * p := by
  induction xs with
  | nil => simp [mass,bill]
  | cons x xs ih =>
    rw [mass,bill,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (high x (by simp)))
      (ih (fun y hy => high y (List.mem_cons_of_mem _ hy)))

theorem trim_yes {x : A} (low : under cost b x) :
    trim cost b (x :: xs) = x :: trim cost b xs := by
  simp [trim,keep,low]

theorem trim_no {x : A} (high : ¬ under cost b x) :
    trim cost b (x :: xs) = trim cost b xs := by
  simp [trim,keep,high]

/-- The first vertex lies below every price average. Zero-weight
    vertices can also be present. -/
theorem head_under {x : A} (chain : Chain cost (x :: xs))
    (ok : Affordable weight cost b (x :: xs)) : under cost b x := by
  intro j
  have low : ∀ a ∈ x :: xs, cost x j ≤ cost a j := by
    intro a mem
    cases List.mem_cons.mp mem with
    | inl eq => subst a; exact Nat.le_refl _
    | inr m => exact (List.pairwise_cons.mp chain).1 a m j
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (lower_bill low) (ok.2 j)) ok.1

theorem trim_pos (chain : Chain cost xs) (ok : Affordable weight cost b xs) :
    0 < mass weight (trim cost b xs) := by
  induction xs with
  | nil => exact ok.1
  | cons x xs ih =>
    rw [trim_yes (head_under chain ok),mass]
    by_cases zero : weight x = 0
    · have rest : Affordable weight cost b xs := by
        simpa only [Affordable,bill,mass,zero,Nat.zero_add,Nat.zero_mul] using ok
      rw [zero,Nat.zero_add]
      exact ih (List.pairwise_cons.mp chain).2 rest
    · omega

theorem trimmed_chain (chain : Chain cost xs) : Chain cost (trim cost b xs) :=
  List.Pairwise.sublist (List.filter_sublist _) chain

theorem trimmed_ok (chain : Chain cost xs) (ok : Affordable weight cost b xs) :
    Affordable weight cost b (trim cost b xs) := by
  refine ⟨trim_pos chain ok,?_⟩
  exact fun j => upper_bill (fun _ mem => (mem_trim.mp mem).2 j)

noncomputable def rejected (cost : A → J → Nat) (b : J → Nat) (xs : List A) :=
  xs.filter (fun x => !(keep cost b x))

theorem mem_rejected {x : A} :
    x ∈ rejected cost b xs ↔ x ∈ xs ∧ ¬ under cost b x := by
  simp [rejected,keep]

theorem mass_split (weight : A → Nat) (cost : A → J → Nat) (b : J → Nat)
    (xs : List A) : mass weight xs =
    mass weight (trim cost b xs) + mass weight (rejected cost b xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mass,ih]
    by_cases h : under cost b x
    · rw [trim_yes h,mass]
      simp [rejected,keep,h,Nat.add_assoc]
    · rw [trim_no h]
      simp only [rejected,keep,List.filter_cons]
      simp [h,mass]
      omega

theorem bill_split (weight : A → Nat) (cost : A → J → Nat) (b : J → Nat)
    (j : J) (xs : List A) : bill weight cost j xs =
    bill weight cost j (trim cost b xs) + bill weight cost j (rejected cost b xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [bill,ih]
    by_cases h : under cost b x
    · rw [trim_yes h,bill]
      simp [rejected,keep,h,Nat.add_assoc]
    · rw [trim_no h]
      simp only [rejected,keep,List.filter_cons]
      simp [h,bill]
      omega

theorem compare_mem (chain : Chain cost xs) {a z : A} (ha : a ∈ xs) (hz : z ∈ xs) :
    (∀ j, cost a j ≤ cost z j) ∨ (∀ j, cost z j ≤ cost a j) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp chain
    cases List.mem_cons.mp ha with
    | inl eq =>
      subst a
      cases List.mem_cons.mp hz with
      | inl eq => subst z; exact Or.inl (fun _ => Nat.le_refl _)
      | inr m => exact Or.inl (head z m)
    | inr ma =>
      cases List.mem_cons.mp hz with
      | inl eq => subst z; exact Or.inr (head a ma)
      | inr mz => exact ih tail ma mz

theorem cheaper (chain : Chain cost xs) {a z : A}
    (ha : a ∈ trim cost b xs) (hz : z ∈ rejected cost b xs) :
    ∀ j, cost a j ≤ cost z j := by
  obtain ⟨ma,low⟩ := mem_trim.mp ha
  obtain ⟨mz,high⟩ := mem_rejected.mp hz
  exact (compare_mem chain ma mz).resolve_right (fun h =>
    high (fun j => Nat.le_trans (h j) (low j)))

theorem scale_sum {j : J} {p q : Nat}
    (le : ∀ x ∈ ys, p ≤ q * cost x j) :
    p * mass weight ys ≤ q * bill weight cost j ys := by
  induction ys with
  | nil => simp [mass,bill]
  | cons x xs ih =>
    rw [mass,bill,Nat.mul_add,Nat.mul_add]
    apply Nat.add_le_add
    · calc
        p * weight x ≤ q * cost x j * weight x :=
          Nat.mul_le_mul_right _ (le x (by simp))
        _ = q * (weight x * cost x j) := by ac_rfl
    · exact ih (fun y hy => le y (List.mem_cons_of_mem _ hy))

/-- The affordable part has no larger average in any coordinate.
    Products are cross-multiplied to avoid truncating division. -/
theorem no_increase (weight : A → Nat) (b : J → Nat)
    (chain : Chain cost xs) (j : J) :
    bill weight cost j (trim cost b xs) * mass weight xs ≤
    mass weight (trim cost b xs) * bill weight cost j xs := by
  rw [mass_split weight cost b xs,bill_split weight cost b j xs,
    Nat.mul_add,Nat.mul_add]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (Nat.mul_comm _ _)
  · exact scale_sum (fun z hz => upper_bill (fun a ha => cheaper chain ha hz j))

/-- Any nontrivial nonnegative rational mixing ratio keeps positive
    mass. Natural coefficients encode arbitrary such ratios up to scale. -/
theorem mixture_positive (chain : Chain cost xs) (ok : Affordable weight cost b xs)
    {m n : Nat} (ratio : 0 < m + n) :
    0 < m * mass weight xs + n * mass weight (trim cost b xs) := by
  by_cases pos : 0 < m
  · have first := Nat.mul_pos pos ok.1
    omega
  · have second := Nat.mul_pos (by omega : 0 < n) (trim_pos chain ok)
    omega

theorem mixture_le (weight : A → Nat) (b : J → Nat)
    (chain : Chain cost xs) (j : J) (m n : Nat) :
    (m * bill weight cost j xs + n * bill weight cost j (trim cost b xs)) *
      mass weight xs ≤
    (m * mass weight xs + n * mass weight (trim cost b xs)) *
      bill weight cost j xs := by
  rw [Nat.add_mul,Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.le_of_eq
    ac_rfl
  · rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (no_increase weight b chain j)

theorem mixture_ok (chain : Chain cost xs) (ok : Affordable weight cost b xs)
    (j : J) (m n : Nat) :
    m * bill weight cost j xs + n * bill weight cost j (trim cost b xs) ≤
    (m * mass weight xs + n * mass weight (trim cost b xs)) * b j := by
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (ok.2 j))
    (Nat.mul_le_mul_left _ ((trimmed_ok chain ok).2 j))

theorem trim_fixed (ok : ∀ x ∈ xs, under cost b x) : trim cost b xs = xs := by
  apply List.filter_eq_self.mpr
  intro x mem
  simp [keep,ok x mem]

end Prices

namespace Diagram

variable (D : Diagram P K) {J : Type w} {b : P}

def charge (K : P → Type v) (price : P → J → Nat) (x : Node K) := price x.grade

/-- Coordinate comparison exactly detects the grade order. -/
def Encodes (price : P → J → Nat) :=
  ∀ p q, D.base.le p q ↔ ∀ j, price p j ≤ price q j

/-- One coordinate per grade. For a finite preorder this uses finitely
    many costs and distinguishes all inequivalent grades. -/
noncomputable def binary (low : Nat) (p i : P) : Nat := by
  let _ := Classical.propDecidable
  exact if D.base.le i p then low + 1 else low

theorem binary_range (low : Nat) (p i : P) :
    low ≤ D.binary low p i ∧ D.binary low p i ≤ low + 1 := by
  by_cases h : D.base.le i p <;> simp [binary,h] <;> omega

theorem binary_encodes (low : Nat) : D.Encodes (D.binary low) := by
  intro p q
  constructor
  · intro h i
    by_cases hp : D.base.le i p
    · have hq := D.base.trans hp h
      simp [binary,hp,hq]
    · have bottom := (D.binary_range low q i).1
      simpa only [binary,if_neg hp] using bottom
  · intro all
    have h := all p
    apply Classical.byContradiction
    intro no
    simp [binary,D.base.refl p,no] at h
    omega

/-- At baseline 2 every real grade is below the optional auxiliary
    price 4 and that price is at most twice any regular price. -/
theorem space_for_auxiliary (p i : P) :
    D.binary 2 p i < 4 ∧ 4 ≤ 2 * D.binary 2 p i := by
  have bounds := D.binary_range 2 p i
  omega

variable {price : P → J → Nat} {xs : List (Node K)}

theorem cost_chain (model : D.Encodes price) (chain : xs.Pairwise D.total.le) :
    Prices.Chain (charge K price) xs := by
  apply List.Pairwise.imp _ chain
  intro x y xy
  obtain ⟨h,_⟩ := xy
  exact (model _ _).mp h

theorem in_level (model : D.Encodes price) {x : Node K} :
    x ∈ Prices.trim (charge K price) (price b) xs ↔
      x ∈ xs ∧ D.base.le x.grade b := by
  rw [Prices.mem_trim, model]
  rfl

theorem nested {c : P} (model : D.Encodes price) (h : D.base.le b c) :
    Prices.trim (charge K price) (price b)
      (Prices.trim (charge K price) (price c) xs) =
      Prices.trim (charge K price) (price b) xs :=
  Prices.trim_nested ((model _ _).mp h) _

theorem fixed (model : D.Encodes price) (ok : ∀ x ∈ xs, D.base.le x.grade b) :
    Prices.trim (charge K price) (price b) xs = xs :=
  Prices.trim_fixed (fun x hx => (model x.grade b).mp (ok x hx))

theorem to_level (ok : ∀ x ∈ xs, D.base.le x.grade b) :
    ∃ ys : List (D.Below b), ys.map Subtype.val = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,eq⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    exact ⟨⟨x,ok x (by simp)⟩ :: ys,by simp [eq]⟩

/-- An affordable weighted chain has a nonempty chain at the threshold
    after trimming, and projection gives a chain in that threshold fiber. -/
theorem trimmed_projection (model : D.Encodes price) (chain : xs.Pairwise D.total.le)
    {weight : Node K → Nat}
    (ok : Prices.Affordable weight (charge K price) (price b) xs) :
    ∃ ys : List (D.Below b),
      ys.map Subtype.val = Prices.trim (charge K price) (price b) xs ∧
      0 < Prices.mass weight (ys.map Subtype.val) ∧
      ys.Pairwise (D.level b).le ∧
      (ys.map (D.retract b)).Pairwise (D.fiber b).le := by
  obtain ⟨ys,eq⟩ := D.to_level (b := b)
    (xs := Prices.trim (charge K price) (price b) xs)
    (fun _ mem => ((D.in_level model).mp mem).2)
  have ordered : (ys.map Subtype.val).Pairwise D.total.le := by
    rw [eq]
    exact List.Pairwise.sublist (List.filter_sublist _) chain
  have below : ys.Pairwise (D.level b).le := by
    have h := List.pairwise_map.mp ordered
    exact h
  refine ⟨ys,eq,?_,below,?_⟩
  · rw [eq]
    exact Prices.trim_pos (D.cost_chain model chain) ok
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h => D.retract_mono b h) below)

end Diagram

end FilteredDiagram
