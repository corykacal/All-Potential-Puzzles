prelude
import Init

/-!
Inverse problem for two rectangular openings, measured on A, B, ABA,
BAB and ABABA. The five band weights represent HH, HF, FH, HL and LH.
F denotes an unconstrained bit. A weight includes both directions of
threshold travel. See BoxReadings.lean for the discrete threshold model.

We prove the inverse and exactly which rail prices work for these
aggregate weights. Integer arithmetic includes half units by doubling
and rational examples by common scaling. The multi-meter argument checks
common positive support. Continuous motion, geometric construction from
bands, and passage to arbitrary reals are outside this file.
-/

namespace RailPairs

structure Readings where
  A : Int
  B : Int
  X : Int
  Y : Int
  Z : Int
  deriving DecidableEq

structure Bands where
  c : Int
  u : Int
  v : Int
  a : Int
  b : Int
  deriving DecidableEq

def measure (p : Int) (w : Bands) : Readings :=
  ⟨3*p + w.c + w.u + w.a,
   3*p + w.c + w.v + w.b,
   5*p + w.c + w.u + w.v + 2*w.a + w.b,
   5*p + w.c + w.u + w.v + w.a + 2*w.b,
   7*p + w.c + w.u + w.v + 3*w.a + 2*w.b⟩

/-- Each opening excludes reset and some band separates the two. -/
def Valid (p : Int) (w : Bands) :=
  0 < p ∧ 0 ≤ w.c ∧ 0 ≤ w.u ∧ 0 ≤ w.v ∧ 0 ≤ w.a ∧ 0 ≤ w.b ∧
  0 < w.c + w.u + w.a ∧ 0 < w.c + w.v + w.b ∧ 0 < w.a + w.b

/-- For alternating words of length 2*n+1, the freely held bands are
    charged once if their high letter occurs. The separating bands are
    charged at each occurrence of the respective letter. -/
def price (p : Int) (w : Bands) (startA : Bool) (n : Nat) : Int :=
  (2*(n : Int)+3)*p + w.c +
  (if startA = false ∧ n = 0 then 0 else w.u) +
  (if startA = true ∧ n = 0 then 0 else w.v) +
  ((n : Int) + (if startA then 1 else 0))*w.a +
  ((n : Int) + (if startA then 0 else 1))*w.b

theorem probes (p : Int) (w : Bands) :
    measure p w =
      ⟨price p w true 0, price p w false 0, price p w true 1,
       price p w false 1, price p w true 2⟩ := by
  simp [measure, price, Int.add_mul]

def predict (r : Readings) (startA : Bool) : Nat → Int
  | 0 => if startA then r.A else r.B
  | n+1 => (if startA then r.X else r.Y) + (n : Int)*(r.Z-r.X)

theorem extrapolate (p : Int) (w : Bands) (startA : Bool) (n : Nat) :
    price p w startA n = predict (measure p w) startA n := by
  have slope : (measure p w).Z - (measure p w).X = 2*p+w.a+w.b := by
    simp only [measure]
    omega
  cases n with
  | zero => cases startA <;> simp [price,predict,measure] <;> omega
  | succ n =>
    rw [predict,slope]
    cases startA <;>
      simp [price, measure, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm _ 2] <;>
      omega

theorem same_readings {p q : Int} {s t : Bands} (eq : measure p s = measure q t)
    (startA : Bool) (n : Nat) : price p s startA n = price q t startA n := by
  rw [extrapolate, extrapolate, eq]

namespace Readings

variable (r : Readings) (p : Int)

def twice : Readings := ⟨2*r.A, 2*r.B, 2*r.X, 2*r.Y, 2*r.Z⟩

def integral := (r.Z - r.Y) % 2 = 0

def alpha := (r.Z - r.Y) / 2

def beta := (r.Z - 2*r.X + r.Y) / 2

def gamma := r.A + r.B - r.X + r.alpha

def u := r.A - r.gamma - r.alpha

def v := r.B - r.gamma - r.beta

def recover : Bands := ⟨r.gamma - 2*p, r.u, r.v, r.alpha - p, r.beta - p⟩

theorem coefficients (w : Bands) :
    (measure p w).alpha = p + w.a ∧ (measure p w).beta = p + w.b ∧
    (measure p w).gamma = 2*p + w.c ∧
    (measure p w).u = w.u ∧ (measure p w).v = w.v := by
  simp only [u, v, gamma, alpha, beta, measure]
  omega

theorem inverse (w : Bands) : measure p w = r ↔ r.integral ∧ w = r.recover p := by
  constructor
  · intro eq
    subst r
    constructor
    · simp only [integral, measure]
      omega
    obtain ⟨ha,hb,hc,hu,hv⟩ := coefficients p w
    unfold recover
    rw [ha,hb,hc,hu,hv]
    rw [show 2*p+w.c-2*p = w.c from by omega,
        show p+w.a-p = w.a from by omega, show p+w.b-p = w.b from by omega]
  rintro ⟨ok,rfl⟩
  cases r
  simp only [integral] at ok
  simp only [measure, recover, u, v, gamma, alpha, beta, Readings.mk.injEq]
  omega

theorem doubled :
    r.twice.integral ∧ r.twice.alpha = r.Z - r.Y ∧
    r.twice.beta = r.Z - 2*r.X + r.Y ∧
    r.twice.gamma = 2*(r.A + r.B - r.X) + (r.Z - r.Y) := by
  simp only [integral, gamma, alpha, beta, twice]
  omega

def Weak := 0 < p ∧ 2*p ≤ r.gamma ∧ p ≤ r.alpha ∧ p ≤ r.beta

def Strict := 3*p < r.A ∧ 3*p < r.B ∧ 2*p < r.alpha + r.beta

def Bounds := 0 ≤ r.u ∧ 0 ≤ r.v ∧ r.Weak p ∧ r.Strict p

def Works := ∃ w, measure p w = r ∧ Valid p w

theorem validity : Valid p (r.recover p) ↔ r.Bounds p := by
  simp only [Valid, recover, Bounds, Weak, Strict, u, v]
  omega

theorem feasible : r.Works p ↔ r.integral ∧ r.Bounds p := by
  constructor
  · rintro ⟨w,eq,valid⟩
    obtain ⟨ok,rfl⟩ := (r.inverse p w).mp eq
    exact ⟨ok,(r.validity p).mp valid⟩
  rintro ⟨ok,bounds⟩
  exact ⟨_, (r.inverse p _).mpr ⟨ok,rfl⟩, (r.validity p).mpr bounds⟩

theorem half_units : r.twice.Works p ↔ r.twice.Bounds p :=
  (r.twice.feasible p).trans (and_iff_right r.doubled.1)

/-- Distinguish the weak ceiling from its strict interior. Integer points
    may miss a fractional ceiling, so no rounding is implicit. -/
def Interior := 0 < p ∧ 2*p < r.gamma ∧ p < r.alpha ∧ p < r.beta

def Tight := 2*p = r.gamma ∨ p = r.alpha ∨ p = r.beta

def Endpoint := r.Weak p ∧ r.Tight p

def Forbidden :=
  (2*p = r.gamma ∧ p = r.alpha ∧ r.u = 0) ∨
  (2*p = r.gamma ∧ p = r.beta ∧ r.v = 0) ∨
  (p = r.alpha ∧ p = r.beta)

theorem strict_test (nonneg : 0 ≤ r.u ∧ 0 ≤ r.v) (ok : r.Weak p) :
    r.Strict p ↔ ¬ r.Forbidden p := by
  simp only [u, v, Weak, Strict, Forbidden] at *
  omega

theorem endpoint_test :
    r.Works p ↔ r.integral ∧ 0 ≤ r.u ∧ 0 ≤ r.v ∧
      (r.Interior p ∨ (r.Endpoint p ∧ ¬ r.Forbidden p)) := by
  rw [feasible]
  apply and_congr Iff.rfl
  simp only [Bounds, Weak, Strict, Interior, Endpoint, Tight, Forbidden, u, v]
  omega

theorem endpoint_max (cap : r.Endpoint p) {q : Int} (other : r.Weak q) : q ≤ p := by
  simp only [Endpoint, Tight, Weak] at *
  omega

theorem down (good : r.Works p) {q : Int} (pos : 0 < q) (le : q ≤ p) : r.Works q := by
  obtain ⟨ok,bounds⟩ := (r.feasible _).mp good
  apply (r.feasible _).mpr
  refine ⟨ok,?_⟩
  simp only [Bounds, Weak, Strict] at bounds ⊢
  omega

theorem interior_iff (ok : r.Weak p) : r.Interior p ↔ ¬ r.Tight p := by
  simp only [Interior, Tight, Weak] at *
  omega

end Readings

/-- A common geometry requires the same bands to be present on every
    meter. Positive weights may vary independently on a present band. -/
def SameSupport (w t : Bands) :=
  (w.c = 0 ↔ t.c = 0) ∧ (w.u = 0 ↔ t.u = 0) ∧ (w.v = 0 ↔ t.v = 0) ∧
  (w.a = 0 ↔ t.a = 0) ∧ (w.b = 0 ↔ t.b = 0)

def SameTies (r s : Readings) (p q : Int) :=
  (2*p = r.gamma ↔ 2*q = s.gamma) ∧
  (p = r.alpha ↔ q = s.alpha) ∧ (p = r.beta ↔ q = s.beta)

def SameFree (r s : Readings) := (r.u = 0 ↔ s.u = 0) ∧ (r.v = 0 ↔ s.v = 0)

theorem support (r s : Readings) (p q : Int) :
    SameSupport (r.recover p) (s.recover q) ↔ SameFree r s ∧ SameTies r s p q := by
  have zero (x y : Int) : x-y = 0 ↔ y = x := by omega
  simp only [Readings.recover, SameSupport, SameFree, SameTies, zero]
  constructor
  · rintro ⟨c,u,v,a,b⟩
    exact ⟨⟨u,v⟩,c,a,b⟩
  rintro ⟨⟨u,v⟩,c,a,b⟩
  exact ⟨c,u,v,a,b⟩

theorem same_edge {r s : Readings} {p q : Int} (ties : SameTies r s p q) :
    r.Tight p ↔ s.Tight q := by
  unfold Readings.Tight
  rw [ties.1, ties.2.1, ties.2.2]

universe u
variable {I : Type u} (R : I → Readings) (P : I → Int)

def Joint :=
  ∃ W : I → Bands, (∀ i, measure (P i) (W i) = R i ∧ Valid (P i) (W i)) ∧
    ∀ i j, SameSupport (W i) (W j)

def Compatible :=
  (∀ i, (R i).integral ∧ 0 ≤ (R i).u ∧ 0 ≤ (R i).v) ∧
  ∀ i j, SameFree (R i) (R j)

def Corner :=
  (∀ i, (R i).Endpoint (P i) ∧ ¬ (R i).Forbidden (P i)) ∧
  ∀ i j, SameTies (R i) (R j) (P i) (P j)

theorem joint_iff :
    Joint R P ↔ (∀ i, (R i).Works (P i)) ∧
      ∀ i j, SameFree (R i) (R j) ∧ SameTies (R i) (R j) (P i) (P j) := by
  constructor
  · rintro ⟨W,h,compat⟩
    refine ⟨fun i => ⟨W i, h i⟩, ?_⟩
    intro i j
    have recover : ∀ k, W k = (R k).recover (P k) :=
      fun k => (((R k).inverse _ _).mp (h k).1).2
    rw [← support, ← recover i, ← recover j]
    exact compat i j
  rintro ⟨available, agree⟩
  refine ⟨fun i => (R i).recover (P i), ?_, fun i j => (support _ _ _ _).mpr (agree i j)⟩
  intro i
  have pair := ((R i).feasible _).mp (available i)
  exact ⟨((R i).inverse _ _).mpr ⟨pair.1, rfl⟩, ((R i).validity _).mpr pair.2⟩

/-- The simultaneous solutions form the open box of strict interiors
    with at most its upper corner. No mixed boundary face survives. -/
theorem joint_shape :
    Joint R P ↔ Compatible R ∧ ((∀ i, (R i).Interior (P i)) ∨ Corner R P) := by
  rw [joint_iff]
  constructor
  · rintro ⟨works,same⟩
    have bounds := fun i => ((R i).feasible _).mp (works i)
    refine ⟨⟨fun i => ⟨(bounds i).1, (bounds i).2.1, (bounds i).2.2.1⟩,
      fun i j => (same i j).1⟩, ?_⟩
    by_cases any : ∃ i, (R i).Tight (P i)
    · obtain ⟨i,hit⟩ := any
      right
      refine ⟨?_,fun i j => (same i j).2⟩
      intro j
      have edge := (same_edge (same i j).2).mp hit
      have b := (bounds j).2
      exact ⟨⟨b.2.2.1, edge⟩,
        ((R j).strict_test _ ⟨b.1,b.2.1⟩ b.2.2.1).mp b.2.2.2⟩
    left
    exact fun i => ((R i).interior_iff _ (bounds i).2.2.2.1).mpr
      (fun hit => any ⟨i,hit⟩)
  rintro ⟨⟨ok,compatible⟩,shape⟩
  constructor
  · intro i
    obtain ⟨par,hu,hv⟩ := ok i
    apply ((R i).endpoint_test _).mpr
    refine ⟨par,hu,hv,?_⟩
    rcases shape with openBox | corner
    · exact Or.inl (openBox i)
    · exact Or.inr (corner.1 i)
  intro i j
  refine ⟨compatible i j, ?_⟩
  rcases shape with openBox | corner
  · have hi := openBox i
    have hj := openBox j
    simp only [SameTies, Readings.Interior] at hi hj ⊢
    omega
  exact corner.2 i j

theorem unique_corner {Q : I → Int} (first : Corner R P) (second : Corner R Q) : P = Q := by
  funext i
  have p := (first.1 i).1
  have q := (second.1 i).1
  exact Int.le_antisymm ((R i).endpoint_max _ q p.1) ((R i).endpoint_max _ p q.1)

namespace Example

/-- The 31-unit side of the five-pass challenge includes its upper rail
    price, with the HH and HL bands absent there. -/
def left : Readings := ⟨11,15,23,25,31⟩

theorem attained (p : Int) : left.Works p ↔ 0 < p ∧ p ≤ 3 := by
  rw [Readings.feasible]
  simp only [Readings.integral, Readings.Bounds, Readings.Weak, Readings.Strict,
    Readings.u, Readings.v, Readings.gamma, Readings.alpha, Readings.beta, left]
  omega

/-- The obstruction at 2 is loss of separation. Both openings still
    exclude reset. Vary the common scale to approach 2 arbitrarily closely. -/
def openPair (s : Int) : Readings := ⟨8*s,8*s,12*s,12*s,16*s⟩

theorem unattained (s p : Int) : (openPair s).Works p ↔ 0 < p ∧ p < 2*s := by
  rw [Readings.feasible]
  simp only [Readings.integral, Readings.Bounds, Readings.Weak, Readings.Strict,
    Readings.u, Readings.v, Readings.gamma, Readings.alpha, Readings.beta, openPair]
  omega

theorem approach (s : Int) (pos : 0 < s) :
    (openPair s).Works (2*s-1) ∧ ¬ (openPair s).Works (2*s) := by
  rw [unattained, unattained]
  omega

/-- These integer observations force fractional band weights when the
    rail price is integral. In doubled units the solution at rail 2 is
    (1,0,0,1,1). -/
def halves : Readings := ⟨4,4,7,7,10⟩

theorem need_half :
    (∀ p, ¬ halves.Works p) ∧ halves.twice.Works 2 := by
  constructor
  · intro p h
    have bad : ¬ halves.integral := by unfold Readings.integral halves; decide
    exact bad ((halves.feasible p).mp h).1
  exact ⟨⟨1,0,0,1,1⟩, by decide, by unfold Valid; decide⟩

end Example

end RailPairs
