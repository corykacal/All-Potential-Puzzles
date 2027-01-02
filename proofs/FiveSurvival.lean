/-!
Append to Survival.lean and check with Lean 4.12 and --stdin.

Finite paths for research/departure/five_survival.md. We use twice the paper's x,
so the fourth value is x0 + 1. There are three stored values and two
stored probabilities. Each edge has its own witnesses for the other
probabilities. The proof uses no consistency condition between those
witnesses at adjacent edges.

Scalar hypotheses describe ordinary ordered arithmetic, interior
mixtures and amp(x) = b*x with b at least two. Probability pairs are
the projection of finite mixtures of point masses. The assumptions on
the code are the stochastic recurrence and coordinate bounds. This
file does not construct the machine or prove compactness or a real
instantiation of the arithmetic.
-/

namespace FiveSurvival
open Survival

inductive Axis | z | u | v | h deriving DecidableEq

structure Pair (D : Type) where
  u : D
  v : D

structure State (D : Type) where
  z : D
  u : D
  v : D
  θ : Pair D

abbrev Prob (W : Type) := Dist Axis W
abbrev Vec (D : Type) := Axis → D

variable {D W : Type} [LE D] [Add D] [Sub D] [Mul D]

def base (S : Scale D W) (t : Pair D) : Vec D
  | .z | .h => S.zero
  | .u => t.u
  | .v => t.v

def code (S : Scale D W) (t : Pair D) : Vec D
  | .h => S.one
  | i => base S t i

def ind (S : Scale D W) : Axis → Vec D
  | .u, .u | .v, .v | .h, .h | .z, .z => S.one
  | _, _ => S.zero

def dot (s t : Pair D) := s.u * t.u + s.v * t.v

def proj (S : Scale D W) (p : Prob W) : Pair D :=
  ⟨S.eval p (ind S .u), S.eval p (ind S .v)⟩

def third (S : Scale D W) (p : Prob W) := S.eval p (ind S .h)

def avg (S : Scale D W) (w : W) (s t : Pair D) : Pair D :=
  ⟨S.mix w s.u t.u,S.mix w s.v t.v⟩

/-- Only the action family, its minimizer P and coupling Q of
    Survival.System are used. Its initial vector and guard are irrelevant. -/
structure Model (D W : Type) [LE D] [Add D] [Sub D] [Mul D] where
  F : System Axis W D
  comm : ∀ x y : D, x+y=y+x
  assoc : ∀ x y z : D, (x+y)+z=x+(y+z)
  zero_add : ∀ x, F.S.zero + x = x
  sub_add : ∀ x y : D, x - y + y = x
  cancel : ∀ {x y : D} (z : D), x + z ≤ y + z ↔ x ≤ y
  zero_mul : ∀ x, F.S.zero * x = F.S.zero
  mul_zero : ∀ x, x * F.S.zero = F.S.zero
  one_mul : ∀ x, F.S.one * x = x
  twice : ∀ x, x * (F.S.one + F.S.one) = x + x
  plus : ∀ w x y a b, F.S.mix w (x+y) (a+b) = F.S.mix w x a + F.S.mix w y b
  times : ∀ w x y t, F.S.mix w x y * t = F.S.mix w (x*t) (y*t)
  amp : D → D
  linear : ∀ x y, amp (x+y) = amp x + amp y
  order : ∀ {x y}, x ≤ y → amp x ≤ amp y
  affine : ∀ w x y, amp (F.S.mix w x y) = F.S.mix w (amp x) (amp y)
  big : F.S.one + F.S.one ≤ amp F.S.one
  γ : D
  atMost : γ ≤ F.S.one
  initial : ∃ p, proj F.S p = ⟨γ,F.S.zero⟩
  heavy : ¬ γ + γ ≤ F.S.one
  rows : ∀ i a, a ∈ F.actions i → γ ≤ F.S.eval a (ind F.S .u)
  t : Nat → Pair D
  range : ∀ k i, F.S.zero ≤ base F.S (t k) i ∧ base F.S (t k) i ≤ F.S.one + F.S.one
  B : Nat → D
  action : ∀ k i, amp (F.P (code F.S (t k)) i) = code F.S (t (k+1)) i + B k

namespace Model
variable (M : Model D W)

local notation "S" => M.F.S
local notation "Z" => M.F.S.zero
local notation "U" => M.F.S.one
local notation "T" => M.F.S.one + M.F.S.one

def φ (k : Nat) := code S (M.t k)
def charge (k : Nat) (s : Pair D) := dot s (M.t k)
def Valid (s : Pair D) := M.γ ≤ s.u ∧ ∃ p, proj S p = s

theorem add_zero (x : D) : x + Z = x := (M.comm _ _).trans (M.zero_add x)

include M in
theorem add_le {a b c d : D} (h : a ≤ b) (g : c ≤ d) : a+c ≤ b+d := by
  apply M.F.S.trans ((M.cancel c).mpr h)
  rw [M.comm b c,M.comm b d]
  exact (M.cancel b).mpr g

theorem add_nonneg {x : D} (a : D) (h : Z ≤ x) : a ≤ a+x := by
  have le := M.add_le (M.F.S.refl a) h
  rw [M.add_zero] at le
  exact le

theorem positive : Z ≤ U := M.F.S.trans M.F.S.low M.F.S.high

theorem mix_dot (k : Nat) (w : W) (s r : Pair D) :
    M.charge k (avg S w s r) = M.F.S.mix w (M.charge k s) (M.charge k r) := by
  simp only [charge,dot,avg,M.times,M.plus]

theorem eval_add (x y : Vec D) (p : Prob W) :
    M.F.S.eval p (fun i => x i + y i) = M.F.S.eval p x + M.F.S.eval p y := by
  induction p with
  | point => rfl
  | join w p q a b => simp only [Scale.eval,a,b,M.plus]

theorem eval_const (x : Vec D) (a : D) (p : Prob W) :
    M.F.S.eval p (fun i => x i + a) = M.F.S.eval p x + a := by
  rw [M.eval_add x (fun _ => a)]
  have eq := M.F.S.antisymm (M.F.S.ceiling (x := fun _ => a) (fun _ => M.F.S.refl a) p)
    (M.F.S.floor (fun _ => M.F.S.refl a) p)
  rw [eq]

theorem eval_amp (x : Vec D) (p : Prob W) :
    M.F.S.eval p (fun i => M.amp (x i)) = M.amp (M.F.S.eval p x) := by
  induction p with
  | point => rfl
  | join w p q a b => simp only [Scale.eval,a,b,M.affine]

theorem projected (k : Nat) (p : Prob W) :
    M.F.S.eval p (base S (M.t k)) = M.charge k (proj S p) := by
  induction p with
  | point i =>
    cases i <;> simp only [Scale.eval,base,ind,charge,dot,proj,
      M.zero_mul,M.one_mul,M.zero_add,M.add_zero]
  | join w p q a b =>
    exact (M.F.S.mix_eq w a b).trans (M.mix_dot k w _ _).symm

theorem split (k : Nat) (p : Prob W) :
    M.F.S.eval p (M.φ k) = M.charge k (proj S p) + third S p := by
  rw [← M.projected]
  unfold third
  rw [← M.eval_add]
  have eq : M.φ k = fun i => base S (M.t k) i + ind S .h i := by
    funext i
    cases i <;> simp only [φ,code,base,ind,M.zero_add,M.add_zero]
  rw [eq]

theorem eval_action (k : Nat) (q : Prob W) :
    M.amp (M.F.S.eval q (M.F.P (M.φ k))) =
      M.charge (k+1) (proj S q) + M.B k + third S q := by
  rw [← M.eval_amp]
  have eq : (fun i => M.amp (M.F.P (M.φ k) i)) = fun i => M.φ (k+1) i + M.B k :=
    funext (M.action k)
  rw [eq,M.eval_const,M.split,M.assoc,M.assoc,M.comm (third S q)]

/-- d represents b*p3 - q3. The existential witnesses belong to this
    transition alone. No distribution appears in State. -/
def Project (s r : Pair D) (d : D) :=
  ∃ p q, M.F.Q p q ∧ proj S p = s ∧ proj S q = r ∧ d + third S q = M.amp (third S p)

theorem projection {s r : Pair D} {d : D} (link : M.Project s r d) (k : Nat) :
    M.charge (k+1) r + M.B k ≤ M.amp (M.charge k s) + d := by
  obtain ⟨p,q,h,rfl,rfl,eq⟩ := link
  have le := M.order (M.F.compare h (M.φ k))
  rw [M.eval_action,M.split,M.linear,← eq,← M.assoc] at le
  exact (M.cancel _).mp le

theorem valid_source {p q : Prob W} (link : M.F.Q p q) : M.Valid (proj S p) := by
  let x := ind S .u
  have floor : ∀ i, M.γ ≤ M.F.P x i := fun i => M.rows i _ (M.F.best_spec x i).1
  exact ⟨M.F.S.trans (M.F.S.floor floor q) (M.F.compare link x),p,rfl⟩

theorem minimize (k : Nat) {r : Pair D} (vr : M.Valid r) :
    ∃ s d, M.Valid s ∧ M.Project s r d ∧
      M.charge (k+1) r + M.B k = M.amp (M.charge k s) + d := by
  obtain ⟨_,q,rfl⟩ := vr
  obtain ⟨p,link,tight⟩ := M.F.tight q (M.φ k)
  let d := M.amp (third S p) - third S q
  have eq : d + third S q = M.amp (third S p) := M.sub_add _ _
  refine ⟨_,d,M.valid_source link,⟨p,q,link,rfl,rfl,eq⟩,?_⟩
  have e := congrArg M.amp tight
  rw [M.eval_action,M.split,M.linear,← eq,← M.assoc] at e
  apply M.F.S.antisymm <;> apply (M.cancel (third S q)).mp <;> rw [e] <;> exact M.F.S.refl _

theorem valid_mix {s r : Pair D} (w : W) (vs : M.Valid s) (vr : M.Valid r) :
    M.Valid (avg S w s r) := by
  obtain ⟨a,p,rfl⟩ := vs
  obtain ⟨b,q,rfl⟩ := vr
  have le := M.F.S.mono w a b
  rw [M.F.S.fixed] at le
  exact ⟨le,.join w p q,rfl⟩

theorem simplex {s : Pair D} (ok : M.Valid s) :
    M.γ ≤ s.u ∧ Z ≤ s.v ∧ s.u + s.v ≤ U := by
  obtain ⟨lo,p,rfl⟩ := ok
  refine ⟨lo,M.F.S.floor (x := ind S .v) ?_ p,?_⟩
  · intro i
    cases i with
    | v => exact M.positive
    | _ => exact M.F.S.refl _
  change M.F.S.eval p (ind S .u) + M.F.S.eval p (ind S .v) ≤ U
  rw [← M.eval_add]
  apply M.F.S.ceiling
  intro i
  cases i <;> simp only [ind,M.zero_add,M.add_zero] <;>
    first | exact M.positive | exact M.F.S.refl _

/-- The dropped probability need not be recoverable even on valid
    projections. Mix a common mass at u with either z or h. -/
theorem hidden (w : W) (room : M.γ ≤ M.F.S.mix w U Z) :
    ∃ p q, M.Valid (proj S p) ∧ proj S p = proj S q ∧ third S p ≠ third S q := by
  let p : Prob W := .join w (.point .u) (.point .z)
  let q : Prob W := .join w (.point .u) (.point .h)
  refine ⟨p,q,⟨room,p,rfl⟩,rfl,?_⟩
  intro eq
  have zero : Z = U := (M.F.S.strict w (M.F.S.refl Z) M.positive eq).2
  have le : U ≤ Z := by rw [zero]; exact M.F.S.refl _
  exact M.F.S.distinct (M.F.S.antisymm M.F.S.low (M.F.S.trans M.F.S.high le))

theorem charge_bounds (k : Nat) {s : Pair D} (ok : M.Valid s) :
    Z ≤ M.charge k s ∧ M.charge k s ≤ T := by
  obtain ⟨_,p,rfl⟩ := ok
  rw [← M.projected]
  exact ⟨M.F.S.floor (fun i => (M.range k i).1) p,M.F.S.ceiling (fun i => (M.range k i).2) p⟩

theorem code_bounds (k : Nat) (i : Axis) : Z ≤ M.φ k i ∧ M.φ k i ≤ T := by
  cases i with
  | h => exact ⟨M.positive,M.add_nonneg U M.positive⟩
  | z => exact M.range k .z
  | u => exact M.range k .u
  | v => exact M.range k .v

theorem baseline (k : Nat) : M.B k ≤ M.amp T := by
  have cap := M.order (M.F.S.ceiling (x := M.φ k) (fun i => (M.code_bounds k i).2)
    (M.F.best (M.φ k) .z))
  change M.amp (M.F.P (code S (M.t k)) .z) ≤ _ at cap
  rw [M.action] at cap
  change Z + M.B k ≤ _ at cap
  rw [M.zero_add] at cap
  exact cap

def read (x : State D) : Vec D
  | .z => x.z
  | .u => x.u
  | .v => x.v
  | .h => x.z + U

def mix (w : W) (x y : State D) : State D :=
  ⟨M.F.S.mix w x.z y.z,M.F.S.mix w x.u y.u,M.F.S.mix w x.v y.v,avg S w x.θ y.θ⟩

theorem read_mix (w : W) (x y : State D) (i : Axis) :
    M.read (M.mix w x y) i = M.F.S.mix w (M.read x i) (M.read y i) := by
  cases i <;> simp only [read,mix,M.plus,M.F.S.fixed]

def full (k : Nat) (s : Pair D) : State D :=
  let v := fun i => M.φ k i - M.charge k s
  ⟨v .z,v .u,v .v,s⟩

theorem filled (k : Nat) (s : Pair D) (i : Axis) :
    M.read (M.full k s) i + M.charge k s = M.φ k i := by
  cases i with
  | h =>
    change (Z - M.charge k s + U) + M.charge k s = U
    rw [M.comm _ U,M.assoc,M.sub_add,M.add_zero]
  | _ => exact M.sub_add _ _

def Box (x : State D) :=
  ∀ i, i ≠ Axis.h → Z ≤ M.read x i + T ∧ M.read x i ≤ T

theorem box_full (k : Nat) {s : Pair D} (ok : M.Valid s) : M.Box (M.full k s) := by
  intro i _
  have h := M.charge_bounds k ok
  have r := M.code_bounds k i
  rw [← M.filled k s i] at r
  exact ⟨M.F.S.trans r.1 (M.add_le (M.F.S.refl _) h.2),
    M.F.S.trans (M.add_nonneg _ h.1) r.2⟩

def Upper (k : Nat) (x : State D) := ∀ i, M.read x i + M.charge k x.θ ≤ M.φ k i

def Rows (x y : State D) (d : D) :=
  ∀ i a, a ∈ M.F.actions i → M.read y i + d ≤ M.amp (M.F.S.eval a (M.read x))

/-- Eliminate d before taking any convex combinations. -/
def Bound (k : Nat) (x y : State D) :=
  ∀ i a, a ∈ M.F.actions i →
    M.read y i + M.charge (k+1) y.θ + M.B k ≤
      M.amp (M.F.S.eval a (M.read x)) + M.amp (M.charge k x.θ)

theorem bound_of_rows (k : Nat) {x y : State D} {d : D}
    (link : M.Project x.θ y.θ d) (rows : M.Rows x y d) : M.Bound k x y := by
  intro i a mem
  rw [M.assoc]
  apply M.F.S.trans (M.add_le (M.F.S.refl _) (M.projection link k))
  rw [M.comm (M.amp (M.charge k x.θ)) d,← M.assoc]
  exact M.add_le (rows i a mem) (M.F.S.refl _)

theorem bound_mix (k : Nat) (w : W) {x y z u : State D}
    (h : M.Bound k x y) (g : M.Bound k z u) : M.Bound k (M.mix w x z) (M.mix w y u) := by
  intro i a mem
  have e : M.read (M.mix w x z) = fun j => M.F.S.mix w (M.read x j) (M.read z j) :=
    funext (M.read_mix w x z)
  have le := M.F.S.mono w (h i a mem) (g i a mem)
  rw [e,M.F.S.affine,M.read_mix]
  dsimp only [mix]
  rw [M.mix_dot,M.mix_dot,M.affine,M.affine]
  simp only [M.plus,M.F.S.fixed] at le
  exact le

theorem forward (k : Nat) {x y : State D} (edge : M.Bound k x y)
    (upper : M.Upper k x) : M.Upper (k+1) y := by
  intro i
  let a := M.F.best (M.φ k) i
  have le := M.order (M.F.S.average upper a)
  rw [M.eval_const,M.linear] at le
  have cap : M.amp (M.F.S.eval a (M.φ k)) = M.φ (k+1) i + M.B k := M.action k i
  rw [cap] at le
  exact (M.cancel (M.B k)).mp (M.F.S.trans (edge i a (M.F.best_spec (M.φ k) i).1) le)

def four := T + T
def five := M.four + U
def six := M.four + T
def start : State D := ⟨M.six,M.six,M.six,⟨M.γ,Z⟩⟩

theorem levels : Z ≤ T ∧ T ≤ M.four ∧ M.four ≤ M.five ∧ M.five ≤ M.six ∧
    ¬ M.six ≤ M.five := by
  have u := M.add_nonneg U M.positive
  have z := M.F.S.trans M.positive u
  refine ⟨z,M.add_nonneg T z,M.add_nonneg M.four M.positive,M.add_le (M.F.S.refl _) u,?_⟩
  intro le
  unfold six five at le
  rw [M.comm M.four T,M.comm M.four U] at le
  have tiny : T ≤ U := (M.cancel _).mp le
  have zero : U ≤ Z := (M.cancel U).mp (by rw [M.zero_add]; exact tiny)
  exact M.F.S.distinct (M.F.S.antisymm M.F.S.low (M.F.S.trans M.F.S.high zero))

theorem bounds_high (k : Nat) {x y : State D} (sx : M.Valid x.θ) (sy : M.Valid y.θ)
    (floor : ∀ i, M.four ≤ M.read x i) (cap : ∀ i, M.read y i ≤ T) : M.Bound k x y := by
  intro i a _
  have le := M.add_le (M.add_le (cap i) (M.charge_bounds (k+1) sy).2) (M.baseline k)
  have big : T + T ≤ M.amp T := by
    rw [M.linear]
    exact M.add_le M.big M.big
  have step := M.F.S.trans le (M.add_le big (M.F.S.refl (M.amp T)))
  rw [← M.linear] at step
  rw [← M.linear]
  exact M.F.S.trans step (M.order (M.F.S.trans (M.F.S.floor floor a)
    (M.add_nonneg _ (M.charge_bounds k sx).1)))

/-- The three generators of the hull in doubled coordinates. -/
inductive Edge : State D → State D → Prop where
  | launch {r} : M.Valid r → Edge M.start (M.full 0 r)
  | go {x y d} : M.Valid x.θ → M.Valid y.θ → M.Box x → M.Box y →
      M.Project x.θ y.θ d → M.Rows x y d → Edge x y
  | extra {x y} : M.Valid x.θ → M.Valid y.θ →
      (∀ i, i ≠ Axis.h → M.four ≤ M.read x i ∧ M.read x i ≤ M.five) →
      (∀ i, i ≠ Axis.h → Z ≤ M.read y i ∧ M.read y i ≤ M.F.S.half) → Edge x y
  | blend {x y z u} (w : W) :
      Edge x y → Edge z u → Edge (M.mix w x z) (M.mix w y u)

structure Properties (x y : State D) : Prop where
  source : M.Valid x.θ
  target : M.Valid y.θ
  top : x.z ≤ M.six
  first : x.z = M.six → M.Upper 0 y
  bound : ∀ k, M.Bound k x y

theorem properties {x y : State D} (h : M.Edge x y) : M.Properties x y := by
  obtain ⟨_,t,f,g,strict⟩ := M.levels
  have early : T ≤ M.five := M.F.S.trans t f
  induction h with
  | @launch r valid =>
    have ok : M.Valid M.start.θ := ⟨M.F.S.refl _,M.initial⟩
    refine ⟨ok,valid,M.F.S.refl _,fun _ i => ?_,fun k => M.bounds_high k ok valid ?_ ?_⟩
    · change M.read (M.full 0 r) i + M.charge 0 r ≤ _
      rw [M.filled]
      exact M.F.S.refl _
    · intro i
      have h := M.F.S.trans f g
      cases i with
      | h => exact M.F.S.trans h (M.add_nonneg _ M.positive)
      | _ => exact h
    intro i
    have cap := (M.code_bounds 0 i).2
    rw [← M.filled 0 r] at cap
    exact M.F.S.trans (M.add_nonneg _ (M.charge_bounds 0 valid).1) cap
  | go sx sy box _ link rows =>
    have le := M.F.S.trans (box .z (by decide)).2 early
    exact ⟨sx,sy,M.F.S.trans le g,fun eq => False.elim (strict (eq ▸ le)),
      fun k => M.bound_of_rows k link rows⟩
  | extra sx sy box small =>
    have le := (box .z (by decide)).2
    refine ⟨sx,sy,M.F.S.trans le g,fun eq => False.elim (strict (eq ▸ le)),
      fun k => M.bounds_high k sx sy ?_ ?_⟩
    · intro i
      cases i with
      | h => exact M.F.S.trans (box .z (by decide)).1 (M.add_nonneg _ M.positive)
      | _ => exact (box _ (by decide)).1
    intro i
    cases i with
    | h => exact M.add_le (M.F.S.trans (small .z (by decide)).2 M.F.S.high) (M.F.S.refl U)
    | _ => exact M.F.S.trans (small _ (by decide)).2 (M.F.S.trans M.F.S.high (M.add_nonneg U M.positive))
  | @blend x y a b w _ _ h g =>
    have le := M.F.S.mono w h.top g.top
    rw [M.F.S.fixed w M.six] at le
    refine ⟨M.valid_mix w h.source g.source,M.valid_mix w h.target g.target,le,?_,
      fun k => M.bound_mix k w (h.bound k) (g.bound k)⟩
    intro eq i
    obtain ⟨p,q⟩ := M.F.S.strict w h.top g.top (eq.trans (M.F.S.fixed w _).symm)
    have mix := M.F.S.mono w (h.first p i) (g.first q i)
    rw [M.F.S.fixed w (M.φ 0 i),M.plus] at mix
    rw [M.read_mix]
    dsimp only [Model.mix]
    rw [M.mix_dot]
    exact mix

def Running (k : Nat) := ∀ i, base S (M.t k) i ≤ U
def Halt (k : Nat) := M.t k = ⟨T,Z⟩

theorem safe_full {k : Nat} (live : M.Running k) {s : Pair D} (valid : M.Valid s) :
    Z ≤ M.read (M.full k s) .h := by
  obtain ⟨_,p,rfl⟩ := valid
  apply (M.cancel (M.charge k (proj S p))).mp
  rw [M.filled,M.zero_add,← M.projected]
  exact M.F.S.ceiling live p

theorem blocked {k : Nat} (halt : M.Halt k) {x : State D} (valid : M.Valid x.θ)
    (upper : M.Upper k x) : ¬ Z ≤ M.read x .h := by
  intro test
  have le := M.F.S.trans (M.add_le test (M.F.S.refl _)) (upper .h)
  rw [M.zero_add] at le
  change dot x.θ (M.t k) ≤ U at le
  rw [halt] at le
  simp only [dot,M.twice,M.mul_zero,M.add_zero] at le
  exact M.heavy (M.F.S.trans (M.add_le valid.1 valid.1) le)

/-- A tight projected comparison lifts to actual continuation rows
    with both endpoint envelopes attained. -/
theorem realize (k : Nat) {r : Pair D} (vr : M.Valid r) :
    ∃ s, M.Valid s ∧ M.Edge (M.full k s) (M.full (k+1) r) := by
  obtain ⟨s,d,vs,link,tight⟩ := M.minimize k vr
  refine ⟨s,vs,.go vs vr (M.box_full _ vs) (M.box_full _ vr) link ?_⟩
  intro i a mem
  have e : M.F.S.eval a (M.read (M.full k s)) + M.charge k s = M.F.S.eval a (M.φ k) := by
    rw [← M.eval_const,funext (M.filled k s)]
  have step := M.order ((M.F.best_spec (M.φ k) i).2 a mem)
  have eq : M.amp (M.F.P (M.φ k) i) = M.φ (k+1) i + M.B k := M.action k i
  rw [eq] at step
  apply (M.cancel (M.amp (M.charge k s))).mp
  rw [← M.linear,e,M.assoc,M.comm d,← tight,← M.assoc,M.filled]
  exact step

def Can (guard : Bool) (x : State D) : Nat → Prop
  | 0 => True
  | n+1 => (guard = true → Z ≤ M.read x .h) ∧ ∃ y, M.Edge x y ∧ Can guard y n

/-- This weaker condition is useful for other launch rules, including
    one-sided estimates as in research/gates/fixed_guard.md. -/
def Trace (k : Nat) (x : State D) : Nat → Prop
  | 0 => True
  | n+1 => M.Valid x.θ ∧ Z ≤ M.read x .h ∧ ∃ y, M.Bound k x y ∧ Trace (k+1) y n

theorem trace (k n : Nat) {x : State D} (path : M.Can true x n) : M.Trace k x n := by
  induction n generalizing k x with
  | zero => trivial
  | succ n ih =>
    obtain ⟨guard,y,e,tail⟩ := path
    have p := M.properties e
    exact ⟨p.source,guard rfl,y,p.bound k,ih (k+1) tail⟩

theorem obstruction (k n : Nat) {x : State D} (upper : M.Upper k x) (path : M.Trace k x n) :
    ∀ j, k ≤ j → j < k+n → ¬ M.Halt j := by
  induction n generalizing k x with
  | zero => intro j lo hi; omega
  | succ n ih =>
    obtain ⟨valid,test,y,edge,tail⟩ := path
    intro j lo hi halt
    by_cases base : k = j
    · subst j
      exact M.blocked halt valid upper test
    exact ih (k+1) (M.forward k edge upper) tail j (by omega) (by omega) halt

theorem backwards (g : Bool) (k n : Nat)
    (live : ∀ j, k ≤ j → j < k+n → g = true → M.Running j) :
    ∃ s, M.Valid s ∧ M.Can g (M.full k s) n := by
  induction n generalizing k with
  | zero => exact ⟨proj S (.point .u),⟨M.atMost,.point .u,rfl⟩,trivial⟩
  | succ n ih =>
    obtain ⟨r,vr,path⟩ := ih (k+1) (fun j lo hi => live j (by omega) (by omega))
    obtain ⟨s,vs,e⟩ := M.realize k vr
    exact ⟨s,vs,fun h => M.safe_full (live k (Nat.le_refl _) (by omega) h) vs,
      _,e,path⟩

theorem construct (g : Bool) (n : Nat)
    (live : ∀ j, j+1 < n → g = true → M.Running j) : M.Can g M.start n := by
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨s,ok,path⟩ := M.backwards g 0 n (fun j _ hi => live j (by omega))
    obtain ⟨z,t,f,g,_⟩ := M.levels
    have zero := M.F.S.trans z (M.F.S.trans t (M.F.S.trans f g))
    exact ⟨fun _ => M.F.S.trans zero (M.add_nonneg _ M.positive),_,.launch ok,path⟩

theorem unrestricted (n : Nat) : M.Can false M.start n :=
  M.construct false n (fun _ _ no => by contradiction)

theorem every_length (live : ∀ j, M.Running j) (n : Nat) : M.Can true M.start n :=
  M.construct true n (fun j _ _ => live j)

theorem first_failure {r : Nat} (live : ∀ j, j < r → M.Running j)
    (stop : M.Halt r) (n : Nat) : M.Can true M.start n ↔ n ≤ r+1 := by
  constructor
  · intro path
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      obtain ⟨_,x,edge,tail⟩ := path
      have upper := (M.properties edge).first rfl
      have no := M.obstruction 0 n upper (M.trace 0 n tail) r (Nat.zero_le _)
      have lim : ¬ r < 0+n := fun later => no later stop
      omega
  · intro le
    exact M.construct true n (fun j hi _ => live j (by omega))

end Model
end FiveSurvival
