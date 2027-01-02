prelude
import Init

/-!
Finite-horizon core of research/departure/survival_prior.md.

The scalar assumptions describe the operations used in the argument.
For real scalars take 0, 1/2 and 1, use strictly interior convex mixing
weights and put shift t x = (1 + x - t)/2. Endpoints of convex segments
need no mixing constructor. A distribution is a finite tree of mixtures
of point masses. Equality of distributions is tested by all expectations,
so different trees representing the same distribution are interchangeable.

The main theorem compares one start and N continuations from a fixed
point with N guard comparisons. The final section uses a running maximum
and a first strict jump. These machine-specific facts, the scalar
instantiation, compactness, geometric dimension and undecidability
are separate from the finite proof.
-/

namespace Survival

universe u v w
variable {I : Type u} {W : Type v} {D : Type w} [LE D]

structure Scale (D : Type w) (W : Type v) [LE D] where
  refl : ∀ a : D, a ≤ a
  trans : ∀ {a b c : D}, a ≤ b → b ≤ c → a ≤ c
  antisymm : ∀ {a b : D}, a ≤ b → b ≤ a → a = b
  total : ∀ a b : D, a ≤ b ∨ b ≤ a
  zero : D
  half : D
  one : D
  low : zero ≤ half
  high : half ≤ one
  distinct : zero ≠ half
  mix : W → D → D → D
  fixed : ∀ t a, mix t a a = a
  mono : ∀ t {x y a b}, x ≤ a → y ≤ b → mix t x y ≤ mix t a b
  strict : ∀ t {x y a b}, x ≤ a → y ≤ b → mix t x y = mix t a b → x = a ∧ y = b
  interchange : ∀ t s x y a b,
    mix t (mix s x y) (mix s a b) = mix s (mix t x a) (mix t y b)
  shift : D → D → D
  shifted : ∀ t s x y, shift t (mix s x y) = mix s (shift t x) (shift t y)
  offset : ∀ t s x y, shift (mix s x y) t = mix s (shift x t) (shift y t)
  increasing : ∀ t {x y}, x ≤ y → shift t x ≤ shift t y
  range : ∀ {t x}, zero ≤ t → t ≤ half → zero ≤ x → x ≤ half →
    zero ≤ shift t x ∧ shift t x ≤ one
  threshold : ∀ t x, half ≤ shift t x ↔ t ≤ x

inductive Dist (I : Type u) (W : Type v) where
  | point (i : I)
  | join (t : W) (p q : Dist I W)

namespace Scale

variable (S : Scale D W)

def eval : Dist I W → (I → D) → D
  | .point i, x => x i
  | .join t p q, x => S.mix t (eval p x) (eval q x)

def Same (p q : Dist I W) := ∀ x, S.eval p x = S.eval q x

theorem average {x y : I → D} (h : ∀ i, x i ≤ y i) (p : Dist I W) :
    S.eval p x ≤ S.eval p y := by
  induction p with
  | point i => exact h i
  | join t _ _ hp hq => exact S.mono t hp hq

theorem floor {x : I → D} {a : D} (h : ∀ i, a ≤ x i) (p : Dist I W) :
    a ≤ S.eval p x := by
  induction p with
  | point i => exact h i
  | join t _ _ hp hq =>
    have le := S.mono t hp hq
    rw [S.fixed] at le
    exact le

theorem ceiling {x : I → D} {a : D} (h : ∀ i, x i ≤ a) (p : Dist I W) :
    S.eval p x ≤ a := by
  induction p with
  | point i => exact h i
  | join t _ _ hp hq =>
    have le := S.mono t hp hq
    rw [S.fixed t a] at le
    exact le

theorem mix_eq (t : W) {x y a b : D} (left : x = a) (right : y = b) :
    S.mix t x y = S.mix t a b := by rw [left,right]

theorem affine (x y : I → D) (t : W) (p : Dist I W) :
    S.eval p (fun i => S.mix t (x i) (y i)) =
      S.mix t (S.eval p x) (S.eval p y) := by
  induction p with
  | point => rfl
  | join s p q hp hq =>
    simp only [eval,hp,hq]
    exact S.interchange s t _ _ _ _

theorem commute (x : I → D) (t : D) (p : Dist I W) :
    S.eval p (fun i => S.shift t (x i)) = S.shift t (S.eval p x) := by
  induction p with
  | point => rfl
  | join s p q hp hq => simp only [eval,hp,hq,S.shifted]

include S in
theorem least {A : Type u} (score : A → D) (xs : List A) (existsItem : ∃ a, a ∈ xs) :
    ∃ a ∈ xs, ∀ b ∈ xs, score a ≤ score b := by
  induction xs with
  | nil => simp at existsItem
  | cons a xs ih =>
    by_cases tail : ∃ b, b ∈ xs
    · obtain ⟨b,yes,minimal⟩ := ih tail
      rcases S.total (score a) (score b) with ab | ba
      · refine ⟨a,List.Mem.head _,?_⟩
        intro c mem
        rcases List.mem_cons.mp mem with rfl | rest
        · exact S.refl _
        exact S.trans ab (minimal c rest)
      refine ⟨b,List.Mem.tail _ yes,?_⟩
      intro c mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ba
      exact minimal c rest
    refine ⟨a,List.Mem.head _,?_⟩
    intro c mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact S.refl _
    exact False.elim (tail ⟨c,rest⟩)

end Scale

structure System (I : Type u) (W : Type v) (D : Type w) [LE D] where
  S : Scale D W
  guard : I
  states : List I
  listed : ∀ i, i ∈ states
  actions : I → List (Dist I W)
  available : ∀ i, ∃ a, a ∈ actions i
  c : I → D
  box : ∀ i, S.zero ≤ c i ∧ c i ≤ S.half

structure State (I : Type u) (W : Type v) (D : Type w) where
  flag : D
  x : I → D
  p : Dist I W

namespace System

variable (F : System I W D)

noncomputable def best (x : I → D) (i : I) :=
  Classical.choose (F.S.least (fun a => F.S.eval a x) (F.actions i) (F.available i))

noncomputable def P (x : I → D) (i : I) := F.S.eval (F.best x i) x

theorem best_spec (x : I → D) (i : I) :
    F.best x i ∈ F.actions i ∧ ∀ a ∈ F.actions i, F.P x i ≤ F.S.eval a x :=
  Classical.choose_spec (F.S.least (fun a => F.S.eval a x) (F.actions i) (F.available i))

noncomputable def V : Nat → I → D
  | 0 => F.c
  | n+1 => F.P (V n)

noncomputable def bottom (n : Nat) :=
  Classical.choose (F.S.least (F.V n) F.states ⟨F.guard,F.listed _⟩)

noncomputable def minimum (n : Nat) := F.V n (F.bottom n)

theorem minimal (n : Nat) (i : I) : F.minimum n ≤ F.V n i :=
  (Classical.choose_spec (F.S.least (F.V n) F.states ⟨F.guard,F.listed _⟩)).2 i (F.listed i)

theorem bounded (n : Nat) (i : I) : F.S.zero ≤ F.V n i ∧ F.V n i ≤ F.S.half := by
  induction n generalizing i with
  | zero => exact F.box i
  | succ n ih =>
    rw [V,P]
    exact ⟨F.S.floor (fun j => (ih j).1) _,F.S.ceiling (fun j => (ih j).2) _⟩

/-- Raw generators (a,e_i) and their convex combinations. -/
inductive Coupled : Dist I W → Dist I W → Prop where
  | vertex (i : I) (a : Dist I W) : a ∈ F.actions i → Coupled a (.point i)
  | blend {a b c d : Dist I W} (t : W) :
      Coupled a b → Coupled c d → Coupled (.join t a c) (.join t b d)

/-- Either endpoint can be presented by any tree with the same expectations. -/
def Q (p q : Dist I W) :=
  ∃ a b, F.Coupled a b ∧ F.S.Same p a ∧ F.S.Same q b

theorem compare {p q : Dist I W} (pair : F.Q p q) (x : I → D) :
    F.S.eval q (F.P x) ≤ F.S.eval p x := by
  obtain ⟨a,b,h,ha,hb⟩ := pair
  rw [ha,hb]
  clear ha hb
  induction h with
  | vertex i a mem => exact (F.best_spec x i).2 a mem
  | blend t _ _ left right => exact F.S.mono t left right

theorem tight (q : Dist I W) (x : I → D) :
    ∃ p, F.Q p q ∧ F.S.eval p x = F.S.eval q (F.P x) := by
  have aux : ∃ p, F.Coupled p q ∧ F.S.eval p x = F.S.eval q (F.P x) := by
    induction q with
    | point i => exact ⟨F.best x i,.vertex i _ (F.best_spec x i).1,rfl⟩
    | join t q r left right =>
      obtain ⟨a,ha,ea⟩ := left
      obtain ⟨b,hb,eb⟩ := right
      exact ⟨_,.blend t ha hb,F.S.mix_eq t ea eb⟩
  obtain ⟨p,h,eq⟩ := aux
  exact ⟨p,⟨p,q,h,fun _ => rfl,fun _ => rfl⟩,eq⟩

theorem blend_Q {p q r s : Dist I W} (t : W) (first : F.Q p q) (second : F.Q r s) :
    F.Q (.join t p r) (.join t q s) := by
  obtain ⟨a,b,h,ha,hb⟩ := first
  obtain ⟨c,d,k,hc,hd⟩ := second
  exact ⟨_,_,.blend t h k,fun x => F.S.mix_eq t (ha x) (hc x),
    fun x => F.S.mix_eq t (hb x) (hd x)⟩

def origin : State I W D := ⟨F.S.zero,fun _ => F.S.zero,.point F.guard⟩

def launched (p : Dist I W) : State I W D :=
  ⟨F.S.half, fun i => F.S.shift (F.S.eval p F.c) (F.c i), p⟩

def blend (t : W) (x y : State I W D) : State I W D :=
  ⟨F.S.mix t x.flag y.flag, fun i => F.S.mix t (x.x i) (y.x i), .join t x.p y.p⟩

def Cube (x : I → D) := ∀ i, F.S.zero ≤ x i ∧ x i ≤ F.S.one

structure Continue (x y : State I W D) : Prop where
  link : F.Q x.p y.p
  test : F.S.half ≤ x.x F.guard
  rows : ∀ i a, a ∈ F.actions i → y.x i ≤ F.S.eval a x.x

/-- The two transition sets, finite mixtures, and changes of tree
    representation that leave a probability distribution unchanged. -/
inductive Edge : State I W D → State I W D → Prop where
  | launch (p : Dist I W) : Edge F.origin (F.launched p)
  | go {x y} : x.flag = F.S.half → y.flag = F.S.half →
      F.Cube x.x → F.Cube y.x → F.Continue x y → Edge x y
  | convex {x y z w} (t : W) :
      Edge x y → Edge z w → Edge (F.blend t x z) (F.blend t y w)
  | present {x y p q} : Edge x y → F.S.Same p x.p → F.S.Same q y.p →
      Edge {x with p := p} {y with p := q}

theorem combine (t : W) {x y z w : State I W D}
    (h : F.Continue x y) (k : F.Continue z w) :
    F.Continue (F.blend t x z) (F.blend t y w) where
  link := F.blend_Q t h.link k.link
  test := by
    have le := F.S.mono t h.test k.test
    rw [F.S.fixed] at le
    exact le
  rows := by
    intro i a mem
    unfold blend
    dsimp only
    rw [F.S.affine]
    exact F.S.mono t (h.rows i a mem) (k.rows i a mem)

structure Ends (x y : State I W D) : Prop where
  low : F.S.zero ≤ x.flag
  high : x.flag ≤ F.S.half
  target : y.flag = F.S.half
  first : x.flag = F.S.zero → ∀ i, y.x i = F.S.shift (F.S.eval y.p F.c) (F.c i)
  later : x.flag = F.S.half → F.Continue x y

/-- Convexifying the transitions preserves both extreme-source tests. -/
theorem endpoints {x y : State I W D} (e : F.Edge x y) : F.Ends x y := by
  induction e with
  | launch p =>
    exact ⟨F.S.refl _, F.S.low, rfl, fun _ _ => rfl,
      fun no => False.elim (F.S.distinct no)⟩
  | go half target _ _ step =>
    exact ⟨half.symm ▸ F.S.low, by rw [half]; exact F.S.refl _, target,
      fun no => False.elim (F.S.distinct (no.symm.trans half)), fun _ => step⟩
  | convex t _ _ a b =>
    constructor
    · have le := F.S.mono t a.low b.low
      rw [F.S.fixed] at le
      exact le
    · have le := F.S.mono t a.high b.high
      rw [F.S.fixed t F.S.half] at le
      exact le
    · exact (F.S.mix_eq t a.target b.target).trans (F.S.fixed t _)
    · intro h i
      have eq := F.S.strict t a.low b.low ((F.S.fixed t _).trans h.symm)
      dsimp only [blend,Scale.eval]
      rw [a.first eq.1.symm,b.first eq.2.symm,F.S.offset]
    · intro h
      have eq := F.S.strict t a.high b.high (h.trans (F.S.fixed t _).symm)
      exact F.combine t (a.later eq.1) (b.later eq.2)
  | present _ hp hq a =>
    refine ⟨a.low,a.high,a.target,?_,?_⟩
    · intro h i
      dsimp only
      rw [hq F.c]
      exact a.first h i
    intro h
    have step := a.later h
    obtain ⟨b,c,link,u,v⟩ := step.link
    exact ⟨⟨b,c,link,fun t => (hp t).trans (u t),fun t => (hq t).trans (v t)⟩,
      step.test, step.rows⟩

/-- The value vector shifted by the charge chosen at launch. -/
noncomputable def envelope (t : D) (k : Nat) (i : I) := F.S.shift t (F.V k i)

noncomputable def full (t : D) (k : Nat) (p : Dist I W) : State I W D :=
  ⟨F.S.half,F.envelope t k,p⟩

def Can (x : State I W D) : Nat → Prop
  | 0 => True
  | n+1 => ∃ y, F.Edge x y ∧ Can y n

theorem forward {x y : State I W D} (step : F.Continue x y) {t : D} {k : Nat}
    (upper : ∀ i, x.x i ≤ F.envelope t k i) :
    ∀ i, y.x i ≤ F.envelope t (k+1) i := by
  intro i
  let a := F.best (F.V k) i
  have ineq := F.S.trans (step.rows i a (F.best_spec (F.V k) i).1) (F.S.average upper a)
  unfold envelope at ineq ⊢
  rw [F.S.commute] at ineq
  exact ineq

theorem backward {x y : State I W D} (step : F.Continue x y) (k : Nat) :
    F.S.eval y.p (F.V (k+1)) ≤ F.S.eval x.p (F.V k) :=
  F.compare step.link (F.V k)

/-- A path with n remaining transitions keeps its entire future
    minimum below the current expectation, and each forward test value
    above the original launch charge. -/
theorem bounds (n k : Nat) {x : State I W D} {t : D}
    (half : x.flag = F.S.half) (upper : ∀ i, x.x i ≤ F.envelope t k i)
    (path : F.Can x n) :
    F.minimum (k+n) ≤ F.S.eval x.p (F.V k) ∧
    ∀ j, k ≤ j → j < k+n → t ≤ F.V j F.guard := by
  induction n generalizing x k with
  | zero =>
    exact ⟨F.S.floor (F.minimal k) x.p,fun j lo hi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨y,edge,tail⟩ := path
    have ends := F.endpoints edge
    have step := ends.later half
    obtain ⟨le,future⟩ := ih (k+1) ends.target (F.forward step upper) tail
    rw [show k + (n+1) = k+1+n by omega]
    refine ⟨F.S.trans le (F.backward step k),?_⟩
    intro j low high
    by_cases same : j = k
    · subst j
      exact (F.S.threshold _ _).mp (F.S.trans step.test (upper F.guard))
    exact future j (by omega) high

def Tests (n : Nat) := ∀ j, j < n → F.minimum n ≤ F.V j F.guard

theorem necessary (n : Nat) (path : F.Can F.origin (n+1)) : F.Tests n := by
  obtain ⟨x,edge,tail⟩ := path
  have parts := F.endpoints edge
  have initial : ∀ i, x.x i ≤ F.envelope (F.S.eval x.p F.c) 0 i := by
    intro i
    rw [parts.first rfl]
    exact F.S.refl _
  obtain ⟨le,future⟩ := F.bounds n 0 parts.target initial tail
  rw [Nat.zero_add] at le future
  exact fun j small => F.S.trans le (future j (Nat.zero_le _) small)

theorem inside {t : D} (range : F.S.zero ≤ t ∧ t ≤ F.S.half) (k : Nat) :
    F.Cube (F.envelope t k) := by
  intro i
  exact F.S.range range.1 range.2 (F.bounded k i).1 (F.bounded k i).2

/-- Any backward pair achieving equality can be combined with the
    largest allowed forward values. The shifted argument uses t
    unchanged, independently of the chosen pair of distributions. -/
theorem realize_step {t : D} (range : F.S.zero ≤ t ∧ t ≤ F.S.half)
    (k : Nat) (guard : t ≤ F.V k F.guard) {p q : Dist I W} (link : F.Q p q) :
    F.Edge (F.full t k p) (F.full t (k+1) q) := by
  apply Edge.go rfl rfl (F.inside range k) (F.inside range (k+1))
  refine ⟨link,(F.S.threshold _ _).mpr guard,?_⟩
  intro i a mem
  dsimp only [full]
  unfold envelope
  rw [F.S.commute]
  exact F.S.increasing t ((F.best_spec (F.V k) i).2 a mem)

theorem construct (n k : Nat) {t : D} (range : F.S.zero ≤ t ∧ t ≤ F.S.half)
    (tests : ∀ j, k ≤ j → j < k+n → t ≤ F.V j F.guard) (last : Dist I W) :
    ∃ p, F.S.eval p (F.V k) = F.S.eval last (F.V (k+n)) ∧ F.Can (F.full t k p) n := by
  induction n generalizing k with
  | zero => exact ⟨last,rfl,trivial⟩
  | succ n ih =>
    obtain ⟨q,eq,tail⟩ := ih (k+1) (fun j low high => tests j (by omega) (by omega))
    obtain ⟨p,link,best⟩ := F.tight q (F.V k)
    rw [show k + (n+1) = k+1+n by omega]
    exact ⟨p,best.trans eq, _, F.realize_step range k (tests k (Nat.le_refl _) (by omega)) link,tail⟩

theorem sufficient (n : Nat) (tests : F.Tests n) : F.Can F.origin (n+1) := by
  let t := F.minimum n
  have range : F.S.zero ≤ t ∧ t ≤ F.S.half := F.bounded n (F.bottom n)
  obtain ⟨p,eq,path⟩ := F.construct n 0 range
    (fun j _ less => tests j (by omega)) (.point (F.bottom n))
  rw [Nat.zero_add] at eq
  have base : F.S.eval p F.c = t := eq
  have initial : F.launched p = F.full t 0 p := by
    unfold launched
    rw [base]
    rfl
  exact ⟨F.launched p,.launch p,initial.symm ▸ path⟩

theorem finite_test (n : Nat) : F.Can F.origin (n+1) ↔ F.Tests n :=
  ⟨F.necessary n,F.sufficient n⟩

/-- Each action takes an average, so later coordinates cannot cross
    a common bound at an earlier time. -/
theorem later_upper (n k : Nat) (le : k ≤ n) {t : D} (cap : ∀ i, F.V k i ≤ t) :
    ∀ i, F.V n i ≤ t := by
  induction n with
  | zero =>
    have eq : k = 0 := by omega
    exact eq ▸ cap
  | succ n ih =>
    by_cases last : k = n+1
    · exact last ▸ cap
    intro i
    rw [V,P]
    exact F.S.ceiling (ih (by omega)) _

theorem later_lower (n k : Nat) (le : k ≤ n) {t : D} (floor : ∀ i, t ≤ F.V k i) :
    ∀ i, t ≤ F.V n i := by
  induction n with
  | zero =>
    have eq : k = 0 := by omega
    exact eq ▸ floor
  | succ n ih =>
    by_cases last : k = n+1
    · exact last ▸ floor
    intro i
    rw [V,P]
    exact F.S.floor (ih (by omega)) _

def Running (k : Nat) := ∀ i, F.V k i ≤ F.V k F.guard

def Jump (k : Nat) :=
  ∀ i a, a ∈ F.actions i → ¬ F.S.eval a (F.V k) ≤ F.V k F.guard

theorem running_tests (n : Nat) (live : ∀ j, j < n → F.Running j) : F.Tests n :=
  fun j small => F.later_upper n j (Nat.le_of_lt small) (live j small) (F.bottom n)

theorem obstruction {r n : Nat} (stop : F.Jump r) (late : r < n) : ¬ F.Tests n := by
  intro tests
  have le : F.minimum (r+1) ≤ F.minimum n :=
    F.later_lower n (r+1) late (F.minimal _) (F.bottom n)
  let i := F.bottom (r+1)
  exact stop i _ (F.best_spec (F.V r) i).1 (F.S.trans le (tests r late))

/-- From one prescribed initial state, a first jump at r permits exactly
    the transition counts 0 through r+1, including the launch. -/
theorem first_failure {r : Nat} (live : ∀ j, j < r → F.Running j)
    (stop : F.Jump r) (n : Nat) : F.Can F.origin n ↔ n ≤ r+1 := by
  cases n with
  | zero => exact ⟨fun _ => Nat.zero_le _,fun _ => trivial⟩
  | succ n =>
    rw [F.finite_test]
    constructor
    · intro tests
      have no : ¬ r < n := fun late => F.obstruction stop late tests
      omega
    intro le
    exact F.running_tests n (fun j small => live j (by omega))

theorem every_length (live : ∀ j, F.Running j) (n : Nat) : F.Can F.origin n := by
  cases n with
  | zero => trivial
  | succ n => exact F.sufficient n (F.running_tests n (fun j _ => live j))

end System
end Survival
