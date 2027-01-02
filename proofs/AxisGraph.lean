prelude
import Init

/-!
Integer layer of research/spaces/axis_graph.md. Indices and times start at zero.
A stage label carries a role. Distinct labels may have identical roles
(for example two loops with the same anchor and birth). Lists below
permit such repetitions. Exactly the empty list, singleton lists and
specified pairs pass the two tests. Strict cap margins are checked after
clearing denominators. This file makes no topological or geometric claim.
-/
namespace AxisGraph

def s (T : Nat) := T + 1
def g (T : Nat) := 2 * s T
def quarter (n T : Nat) := (n+2) * g T
def D (n T : Nat) := 4 * quarter n T
def f (n T i : Nat) := 2 * quarter n T + (i+1) * g T
def h (n T i : Nat) := (n-i+1) * g T

variable {n T t i j b : Nat}

theorem gap (T : Nat) : g T = 2 * (T+1) := rfl

theorem scale (n T : Nat) : 2 * g T ≤ quarter n T :=
  Nat.mul_le_mul_right _ (by omega)

theorem scale_pos (n T : Nat) : 2 ≤ D n T := by
  have q := scale n T
  have e := gap T
  unfold D
  omega

theorem complementary (T : Nat) (hi : i < n) :
    f n T i + h n T i = 3 * quarter n T := by
  unfold f h
  rw [Nat.add_assoc, ← Nat.add_mul, show i+1+(n-i+1) = n+2 by omega]
  change 2 * quarter n T + quarter n T = _
  omega

theorem position (T : Nat) (hi : i < n) :
    2 * quarter n T + g T ≤ f n T i ∧ f n T i + 1 < D n T ∧
    2 * g T ≤ h n T i ∧ h n T i < quarter n T := by
  have e := complementary T hi
  have z := gap T
  have a : g T ≤ (i+1) * g T := by
    simpa using Nat.mul_le_mul_right (g T) (show 1 ≤ i+1 by omega)
  have c : 2 * g T ≤ h n T i := Nat.mul_le_mul_right _ (by omega)
  unfold D
  unfold f at *
  omega

theorem f_gap (n T : Nat) (ij : i < j) : f n T i + g T ≤ f n T j := by
  unfold f
  have a := Nat.mul_le_mul_right (g T) (show i+1+1 ≤ j+1 by omega)
  rw [Nat.succ_mul] at a
  omega

theorem h_gap (T : Nat) (ij : i < j) (hj : j < n) :
    h n T j + g T ≤ h n T i := by
  have a := f_gap n T ij
  have c := complementary T hj
  have d := complementary T (Nat.lt_trans ij hj)
  omega

inductive Role where
  | station (i : Nat) (aux : Bool)
  | connector (i b : Nat)
  | bridge (i b : Nat)

open Role

def Valid (n T : Nat) : Role → Prop
  | station i _ => i < n
  | connector i b => i < n ∧ b ≤ T
  | bridge i b => i+1 < n ∧ b ≤ T

structure Bill where
  x : Nat
  y : Nat

def charge (n T : Nat) : Role → Bill
  | station i false => ⟨f n T i, h n T i - s T⟩
  | station i true => ⟨f n T i + 1, h n T i⟩
  | connector i b => ⟨D n T - f n T i - 1, D n T - h n T i + b⟩
  | bridge i b => ⟨D n T - f n T (i+1), D n T - h n T i + s T + b⟩

def Fits (n T t : Nat) (a : Bill) := a.x ≤ D n T ∧ a.y ≤ D n T + t

def cost (n T : Nat) : List Role → Bill
  | [] => ⟨0,0⟩
  | u::l => ⟨(charge n T u).x + (cost n T l).x, (charge n T u).y + (cost n T l).y⟩

def Pass (n T t : Nat) (l : List Role) := Fits n T t (cost n T l)

def Left : Role → Prop
  | station _ _ => True
  | _ => False

variable {u v w : Role}

/-- All weights divided by D lie in (0,1]. Stages on the left spend
    over half the fixed cap, the others over half the largest dial cap. -/
theorem bounds (hu : Valid n T u) :
    let a := charge n T u
    0 < a.x ∧ a.x ≤ D n T ∧ 0 < a.y ∧ a.y ≤ D n T ∧
      (Left u → D n T < 2*a.x) ∧ (¬Left u → D n T + T < 2*a.y) := by
  have z := gap T
  have q := scale n T
  cases u with
  | station i aux =>
    have p := position T (show i < n from hu)
    cases aux <;> simp [charge, Left, s] <;> unfold D at * <;> omega
  | connector i b =>
    obtain ⟨hi,hb⟩ := hu
    have p := position T hi
    simp [charge,Left]
    unfold D at *
    omega
  | bridge i b =>
    obtain ⟨hi,hb⟩ := hu
    have p := position T hi
    have p' := position T (show i < n by omega)
    simp [charge,Left,s]
    unfold D at *
    omega

theorem singleton (hu : Valid n T u) (t : Nat) : Pass n T t [u] := by
  have p := bounds hu
  simp only [Pass,Fits,cost,Nat.add_zero]
  omega

theorem opposite (hu : Valid n T u) (hv : Valid n T v) (ht : t ≤ T)
    (p : Pass n T t [u,v]) : Left u ↔ ¬ Left v := by
  have a := bounds hu
  have c := bounds hv
  simp only [Pass,Fits,cost,Nat.add_zero] at p
  constructor
  · intro lu lv
    have u' := a.2.2.2.2.1 lu
    have v' := c.2.2.2.2.1 lv
    omega
  · intro nv
    apply Classical.byContradiction
    intro nu
    have u' := a.2.2.2.2.2 nu
    have v' := c.2.2.2.2.2 nv
    omega

/-- Oriented incidence. The bridge at j targets j and j+1. -/
def Link (t : Nat) : Role → Role → Prop
  | station i false, connector j _ => i = j
  | station i true, connector j b => i = j ∧ b ≤ t
  | station i false, bridge j b => i = j+1 ∨ (i = j ∧ b ≤ t)
  | _, _ => False

def Adjacent (t : Nat) (u v : Role) := Link t u v ∨ Link t v u

theorem connector_test (hi : i < n) (hj : j < n) (hb : b ≤ T) (ht : t ≤ T)
    (aux : Bool) :
    Pass n T t [station i aux,connector j b] ↔
      Link t (station i aux) (connector j b) := by
  have a := position T hi
  have c := position T hj
  have z := gap T
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have h' := h_gap T lt hj
    cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega
  · subst i
    cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega
  · have f' := f_gap n T gt
    cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega

theorem bridge_test (hi : i < n) (hj : j+1 < n) (hb : b ≤ T) (ht : t ≤ T)
    (aux : Bool) :
    Pass n T t [station i aux,bridge j b] ↔
      Link t (station i aux) (bridge j b) := by
  have a := position T hi
  have c := position T hj
  have hj' : j < n := by omega
  have d := position T hj'
  have z := gap T
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have h' := h_gap T lt hj'
    cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega
  · subst i
    have f' := f_gap n T (show j < j+1 by omega)
    cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega
  · rcases Nat.eq_or_lt_of_le (show j+1 ≤ i from gt) with eq | lt
    · subst i
      have h' := h_gap T (show j < j+1 by omega) hj
      cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega
    · have f' := f_gap n T lt
      cases aux <;> simp [Pass,Fits,cost,charge,Link,s] <;> unfold D at * <;> omega

theorem swap (n T t : Nat) (u v : Role) : Pass n T t [u,v] ↔ Pass n T t [v,u] := by
  simp only [Pass,Fits,cost,Nat.add_zero,Nat.add_comm]

theorem link_sides (l : Link t u v) : Left u ∧ ¬ Left v := by
  cases u with
  | station i a => cases a <;> cases v <;> simp [Left,Link] at l ⊢
  | connector => cases v <;> simp [Link] at l
  | bridge => cases v <;> simp [Link] at l

theorem oriented (hu : Valid n T u) (hv : Valid n T v) (ht : t ≤ T)
    (lu : Left u) (rv : ¬ Left v) : Pass n T t [u,v] ↔ Link t u v := by
  cases u with
  | station i a =>
    cases v with
    | station => exact False.elim (rv trivial)
    | connector => exact connector_test hu hv.1 hv.2 ht a
    | bridge => exact bridge_test hu hv.1 hv.2 ht a
  | connector => exact False.elim lu
  | bridge => exact False.elim lu

theorem pair (hu : Valid n T u) (hv : Valid n T v) (ht : t ≤ T) :
    Pass n T t [u,v] ↔ Adjacent t u v := by
  constructor
  · intro p
    by_cases lu : Left u
    · exact Or.inl ((oriented hu hv ht lu ((opposite hu hv ht p).mp lu)).mp p)
    · have p' := (swap _ _ _ _ _).mp p
      exact Or.inr ((oriented hv hu ht ((opposite hv hu ht p').mpr lu) lu).mp p')
  · rintro (l | l)
    · exact (oriented hu hv ht (link_sides l).1 (link_sides l).2).mpr l
    · exact (swap _ _ _ _ _).mpr
        ((oriented hv hu ht (link_sides l).1 (link_sides l).2).mpr l)

theorem no_triangle (hu : Valid n T u) (hv : Valid n T v) (hw : Valid n T w)
    (ht : t ≤ T) (uv : Pass n T t [u,v]) (uw : Pass n T t [u,w]) :
    ¬ Pass n T t [v,w] := by
  intro vw
  have a := opposite hu hv ht uv
  have c := opposite hu hw ht uw
  have d := opposite hv hw ht vw
  by_cases lv : Left v
  · exact a.mp (c.mpr (d.mp lv)) lv
  · exact c.mp (a.mpr lv) (by
      apply Classical.byContradiction
      exact fun nw => lv (d.mpr nw))

theorem no_triple (hu : Valid n T u) (hv : Valid n T v) (hw : Valid n T w)
    (ht : t ≤ T) (l : List Role) : ¬ Pass n T t (u::v::w::l) := by
  intro p
  apply no_triangle hu hv hw ht
  all_goals simp only [Pass,Fits,cost] at p ⊢ <;> omega

def Face (t : Nat) : List Role → Prop
  | [] => True
  | [_] => True
  | [u,v] => Adjacent t u v
  | _ => False

theorem exact_faces {l : List Role} (valid : ∀ u, u ∈ l → Valid n T u) (ht : t ≤ T) :
    Pass n T t l ↔ Face t l := by
  match l with
  | [] => simp [Pass,Fits,cost,Face]
  | [u] => exact iff_true_intro (singleton (valid u (by simp)) t)
  | [u,v] => exact pair (valid u (by simp)) (valid v (by simp)) ht
  | u::v::w::l =>
    exact iff_false_intro (no_triple (valid u (by simp)) (valid v (by simp))
      (valid w (by simp)) ht l)

theorem persists {l : List Role} {t' : Nat} (p : Pass n T t l) (up : t ≤ t') :
    Pass n T t' l := by
  unfold Pass Fits at *
  omega

/-! A travel cap minus the fixed housing baseline is measured in units
    of 1/(D*q), where q is any positive integer. The nominal cap above
    baseline is (2*k+1)*q in these units. An error strictly below 1/D
    places its numerator in the open interval below. -/
structure Reading where
  q : Nat
  cap : Nat

def Window (k : Nat) (a : Reading) :=
  0 < a.q ∧ 2*k*a.q < a.cap ∧ a.cap < 2*(k+1)*a.q

def Allowed (a : Reading) (amount : Nat) := 2*amount*a.q ≤ a.cap

theorem window_iff (k : Nat) (a : Reading) :
    Window k a ↔ 0 < a.q ∧ (2*k+1)*a.q < a.cap + a.q ∧
      a.cap < (2*k+1)*a.q + a.q := by
  unfold Window
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.add_mul]
  omega

theorem center (k q : Nat) (hq : 0 < q) : Window k ⟨q,(2*k+1)*q⟩ := by
  rw [window_iff]
  simp [hq]

theorem row_margin {a : Reading} {k : Nat} (w : Window k a) (amount : Nat) :
    Allowed a amount ↔ amount ≤ k := by
  obtain ⟨_,lo,hi⟩ := w
  unfold Allowed
  constructor
  · intro p
    by_cases e : amount ≤ k
    · exact e
    · have z := Nat.mul_le_mul_right a.q (show 2*(k+1) ≤ 2*amount by omega)
      omega
  · intro p
    have z := Nat.mul_le_mul_right a.q (show 2*amount ≤ 2*k by omega)
    omega

/-- At the upper endpoint the next unit is accepted. -/
theorem upper_endpoint (k q : Nat) :
    Allowed ⟨q,2*(k+1)*q⟩ (k+1) ∧ ¬ (k+1 ≤ k) := by
  simp [Allowed]

/-- Distinct levels stay ordered even with different denominators. -/
theorem dial_order {a a' : Reading} {t' L : Nat} (lt : t < t')
    (w : Window (L + t) a) (w' : Window (L + t') a') :
    a.cap*a'.q < a'.cap*a.q := by
  have lo := Nat.mul_lt_mul_of_pos_right w'.2.1 w.1
  have hi := Nat.mul_lt_mul_of_pos_right w.2.2 w'.1
  rw [Nat.mul_right_comm (2*(L+t'))] at lo
  have z := Nat.mul_le_mul_right a'.q (Nat.mul_le_mul_right a.q
    (show 2*(L+t+1) ≤ 2*(L+t') by omega))
  exact Nat.lt_trans (Nat.lt_of_lt_of_le hi z) lo

/-- On the horizontal axis use the deficit below 2*N*M, in the same
    units. Its nominal value is D*q. The resulting c is deficit/(2*D*q),
    so the conclusion gives 1/4 < c < 1 as required by the housing. -/
theorem horizontal_margin {L : Nat} (large : 2 ≤ L) {q deficit : Nat} (hq : 0 < q)
    (lo : L*q < deficit + q) (hi : deficit < L*q + q) :
    L*q < 2*deficit ∧ deficit < 2*(L*q) := by
  have z := Nat.mul_le_mul_right q large
  omega

def Measured (n T : Nat) (a d : Reading) (l : List Role) :=
  Allowed a (cost n T l).x ∧ Allowed d (cost n T l).y

theorem stable_faces {l : List Role} (valid : ∀ u, u ∈ l → Valid n T u) (ht : t ≤ T)
    {a d : Reading} (fixed : Window (D n T) a) (dial : Window (D n T+t) d) :
    Measured n T a d l ↔ Face t l := by
  rw [Measured,row_margin fixed,row_margin dial]
  exact exact_faces valid ht

/-! Sharpness for the actual integer support tests. -/

/-- A permanent connector saturates the fixed bound with its auxiliary
    at every level. Every downward error greater than 1/D loses that pair. -/
theorem permanent_loss (hi : i < n) (ht : t ≤ T) {a : Reading}
    (under : a.cap < 2 * D n T * a.q) (d : Reading) :
    Pass n T t [station i true,connector i 0] ∧
    ¬ Measured n T a d [station i true,connector i 0] := by
  have p := position T hi
  have x : (cost n T [station i true,connector i 0]).x = D n T := by
    simp [cost,charge]
    omega
  refine ⟨(connector_test hi hi (Nat.zero_le _) ht true).mpr ⟨rfl,Nat.zero_le t⟩,?_⟩
  intro pass
  have fixed := pass.1
  rw [Allowed,x] at fixed
  omega

/-- At any bridge, an upward error of exactly 1/D on the fixed charge
    cap creates the forbidden pair with the right auxiliary. -/
theorem bridge_leak (hj : j+1 < n) (hb : b ≤ T) (ht : t ≤ T) {d : Reading}
    (dial : Window (D n T+t) d) {q : Nat} (_hq : 0 < q) :
    ¬ Pass n T t [station (j+1) true,bridge j b] ∧
    Measured n T ⟨q,2*(D n T+1)*q⟩ d [station (j+1) true,bridge j b] := by
  have p := position T hj
  have c := position T (show j < n by omega)
  have h' := h_gap T (show j < j+1 by omega) hj
  have z := gap T
  have a : (cost n T [station (j+1) true,bridge j b]).x = D n T + 1 := by
    simp [cost,charge]
    omega
  have y : (cost n T [station (j+1) true,bridge j b]).y ≤ D n T + t := by
    simp [cost,charge,s]
    unfold D at *
    omega
  refine ⟨fun pass => (bridge_test hj hj hb ht true).mp pass,?_,(row_margin dial _).mpr y⟩
  rw [Allowed,a]
  exact Nat.le_refl _

/-- For either kind of timed arm, the delayed pair spends precisely
    D+b on the second row. One step before birth the upper endpoint leaks. -/
theorem delayed_exact (hi : i < n) (T b : Nat) :
    cost n T [station i true,connector i b] = ⟨D n T,D n T+b⟩ ∧
    (i+1 < n → (cost n T [station i false,bridge i b]).y = D n T+b) := by
  have p := position T hi
  have z := gap T
  simp [cost,charge,s]
  unfold D at *
  omega

/-- Even restricting to A and the permanent connector at each station,
    no single additive row can reproduce the prescribed pairs on two
    distinct stations. This is a statement about the same labelled pairs. -/
theorem one_row_obstruction (n : Nat) (two : 2 ≤ n) (t : Nat)
    (price : Role → Nat) (L : Nat) :
    ¬ (∀ i j, i < n → j < n →
      (price (station i false) + price (connector j 0) ≤ L ↔
        Adjacent t (station i false) (connector j 0))) := by
  intro repr
  have a := repr 0 0 (by omega) (by omega)
  have c := repr 1 1 (by omega) (by omega)
  have x := repr 0 1 (by omega) (by omega)
  have y := repr 1 0 (by omega) (by omega)
  simp [Adjacent,Link] at a c x y
  omega

/-! A smaller common denominator. Keep the role table and allow zero
    weights, as permitted in the stable housing. With s = T+1 use
      limit = (4*n-1)*s, front_i = (2*n+2*i)*s, rear_i = limit - front_i.
    The two offsets are constant on each side, so opposite-side pairs
    retain both slacks exactly. Same-side exclusions are proved anew. -/

namespace Compact

def half (n T : Nat) := n * g T
def limit (n T : Nat) := 2 * half n T - s T
def front (n T i : Nat) := half n T + i * g T
def rear (n T i : Nat) := limit n T - front n T i

theorem formula {n : Nat} (hn : 0 < n) (T : Nat) :
    limit n T = (4*n-1)*s T ∧ 2 ≤ limit n T ∧ 2*limit n T < D n T := by
  have a : g T ≤ half n T := by
    simpa [half] using Nat.mul_le_mul_right (g T) hn
  have q : quarter n T = half n T + 2*g T := Nat.add_mul _ _ _
  have z : (4*n-1)*s T + s T = 2*half n T := by
    have h := Nat.add_mul (4*n-1) 1 (s T)
    rw [show 4*n-1+1 = 4*n by omega,Nat.one_mul, Nat.mul_assoc] at h
    unfold half g
    rw [← h, ← Nat.mul_assoc n 2, Nat.mul_comm n 2,Nat.mul_assoc]
    omega
  unfold D limit
  have e := gap T
  unfold s at *
  omega

def bill (n T : Nat) : Role → Bill
  | station i false => ⟨front n T i, rear n T i - s T⟩
  | station i true => ⟨front n T i + 1, rear n T i⟩
  | connector i b => ⟨rear n T i - 1, front n T i + b⟩
  | bridge i b => ⟨rear n T i - g T, front n T i + s T + b⟩

theorem room (hi : i < n) (T : Nat) :
    front n T i + s T ≤ limit n T ∧ half n T ≤ front n T i := by
  have e := Nat.mul_le_mul_right (g T) (show i+1 ≤ n by omega)
  rw [Nat.succ_mul] at e
  change i * g T + g T ≤ half n T at e
  have z : g T = 2*s T := rfl
  unfold limit front
  omega

theorem next (n T i : Nat) : front n T (i+1) = front n T i + g T := by
  simp only [front,Nat.succ_mul,Nat.add_assoc]

theorem bounds (hu : Valid n T u) :
    let a := bill n T u
    a.x ≤ limit n T ∧ a.y ≤ limit n T ∧
      (Left u → limit n T < 2*a.x) ∧ (¬ Left u → limit n T + T < 2*a.y) := by
  have e : limit n T = 2 * half n T - s T := rfl
  have z := gap T
  have y : s T = T+1 := rfl
  cases u with
  | station i a =>
    have p := room (show i < n from hu) T
    cases a <;> simp [bill,Left,rear] <;> omega
  | connector i b =>
    obtain ⟨hi,hb⟩ := hu
    have p := room hi T
    simp [bill,Left,rear]
    omega
  | bridge i b =>
    obtain ⟨hi,hb⟩ := hu
    have p := room hi T
    rw [next] at p
    have c := room (show i < n by omega) T
    simp [bill,Left,rear]
    omega

theorem shifts (hi : i < n) (T : Nat) :
    f n T i = front n T i + half n T + 10*s T ∧
    h n T i = rear n T i + 3*s T ∧
    D n T = limit n T + 2*half n T + 17*s T := by
  have q : quarter n T = half n T + 2*g T := Nat.add_mul _ _ _
  have z : g T = 2*s T := rfl
  have e := complementary T hi
  have p := room hi T
  have d : limit n T = 2*half n T - s T := rfl
  have a : f n T i = 2*quarter n T + (i*g T + g T) := by rw [f,Nat.succ_mul i]
  have c : front n T i = half n T + i*g T := rfl
  unfold D rear
  omega

theorem offsets (hu : Valid n T u) :
    let a := charge n T u
    let c := bill n T u
    (Left u → a.x = c.x + half n T + 10*s T ∧ a.y = c.y + 3*s T) ∧
    (¬ Left u → a.x = c.x + half n T + 7*s T ∧ a.y = c.y + 2*half n T + 14*s T) := by
  have z : g T = 2*s T := rfl
  have y : s T = T+1 := rfl
  cases u with
  | station i a =>
    have sh := shifts (show i < n from hu) T
    have p := room (show i < n from hu) T
    unfold rear at sh
    cases a <;> simp [charge,bill,Left,rear] <;> omega
  | connector i b =>
    obtain ⟨hi,_⟩ := hu
    have sh := shifts hi T
    have p := room hi T
    unfold rear at sh
    simp [charge,bill,Left,rear]
    omega
  | bridge i b =>
    obtain ⟨hi,_⟩ := hu
    have sh := shifts (show i < n by omega) T
    have f' := (shifts hi T).1
    have p := room hi T
    rw [next] at p f'
    unfold rear at sh
    simp [charge,bill,Left,rear]
    omega

def total (n T : Nat) : List Role → Bill
  | [] => ⟨0,0⟩
  | u::l => ⟨(bill n T u).x + (total n T l).x, (bill n T u).y + (total n T l).y⟩

def Affordable (n T t : Nat) (l : List Role) :=
  (total n T l).x ≤ limit n T ∧ (total n T l).y ≤ limit n T + t

theorem pair_iff (hu : Valid n T u) (hv : Valid n T v) (ht : t ≤ T) :
    Affordable n T t [u,v] ↔ Pass n T t [u,v] := by
  have x := offsets hu
  have y := offsets hv
  have a := bounds hu
  have c := bounds hv
  have scaleDiff : D n T = limit n T + 2*half n T + 17*s T := by
    have h : 0 < n := by cases u <;> simp [Valid] at hu <;> omega
    exact (shifts h T).2.2
  have p := opposite hu hv ht
  simp only [Pass,Fits,cost,Affordable,total,Nat.add_zero] at p ⊢
  by_cases lu : Left u
  · by_cases lv : Left v
    · have l := a.2.2.1 lu
      have r := c.2.2.1 lv
      exact iff_of_false (by omega) (fun yes => (p yes).mp lu lv)
    · have l := x.1 lu
      have r := y.2 lv
      omega
  · by_cases lv : Left v
    · have l := x.2 lu
      have r := y.1 lv
      omega
    · have l := a.2.2.2 lu
      have r := c.2.2.2 lv
      exact iff_of_false (by omega) (fun yes => lu ((p yes).mpr lv))

theorem compact_faces {l : List Role} (valid : ∀ u, u ∈ l → Valid n T u) (ht : t ≤ T) :
    Affordable n T t l ↔ Face t l := by
  match l with
  | [] => simp [Affordable,total,Face]
  | [u] =>
    have bnd := bounds (valid u (by simp))
    simp [Affordable,total,Face]
    omega
  | [u,v] =>
    have a := valid u (by simp)
    have c := valid v (by simp)
    exact (pair_iff a c ht).trans (pair a c ht)
  | u::v::w::l =>
    have a := valid u (by simp)
    have c := valid v (by simp)
    have d := valid w (by simp)
    apply iff_false_intro
    intro p
    apply no_triangle a c d ht
    · apply (pair_iff a c ht).mp
      simp only [Affordable,total] at p ⊢
      omega
    · apply (pair_iff a d ht).mp
      simp only [Affordable,total] at p ⊢
      omega
    · apply (pair_iff c d ht).mp
      simp only [Affordable,total] at p ⊢
      omega

theorem compact_stable {l : List Role} (valid : ∀ u, u ∈ l → Valid n T u) (ht : t ≤ T)
    {a d : Reading} (fixed : Window (limit n T) a) (dial : Window (limit n T+t) d) :
    (Allowed a (total n T l).x ∧ Allowed d (total n T l).y) ↔ Face t l := by
  rw [row_margin fixed,row_margin dial]
  exact compact_faces valid ht

/-- Tight fixed charge at every permanent station. At each bridge the
    right auxiliary misses by one charge and already fits the dial. -/
theorem fixed_boundary (hi : i < n) (T : Nat) :
    (total n T [station i true,connector i 0]).x = limit n T ∧
    ∀ j b, j+1 < n → b ≤ T →
      (total n T [station (j+1) true,bridge j b]).x = limit n T + 1 ∧
      (total n T [station (j+1) true,bridge j b]).y ≤ limit n T := by
  have y : s T = T+1 := rfl
  have z := gap T
  constructor
  · have a := room hi T
    simp [total,bill,rear]
    omega
  · intro j b hj hb
    have a := room hj T
    rw [next] at a
    simp [total,bill,rear,next]
    omega

/-- Necessary arithmetic for a universal implementation of this exact
    integer role table. Consider the instance with every bridge and
    two distinct connectors at station 0 born at 0. At the last time,
    A_i must fit its bridge but not the next permanent connector. Two
    copies of the initial connector must not fit each other. A_0 and
    B_0 must fail the fixed first row. All charges are nonnegative.
    F and H are arbitrary integer profiles in place of front and rear. -/
structure Template (n T L : Nat) (F H : Nat → Nat) : Prop where
  valid : ∀ i, i < n → F i + 1 ≤ L ∧ s T ≤ H i ∧ H i ≤ L
  toBridge : ∀ i, i+1 < n → F i + (L - F (i+1)) ≤ L
  offConnector : ∀ i, i+1 < n →
    ¬ (F i + (L - F (i+1) - 1) ≤ L ∧ H i - s T + (L - H (i+1)) ≤ L + T)
  above : L < F 0 + (F 0+1)
  below : ¬ (2 * (L - F 0 - 1) ≤ L ∧ 2 * (L - H 0) ≤ L + T)

variable {L : Nat} {F H : Nat → Nat}

theorem forced_gap (fit : Template n T L F H) (hi : i+1 < n) :
    H (i+1) + g T ≤ H i := by
  have a := fit.valid i (by omega)
  have b' := fit.valid (i+1) hi
  have edge := fit.toBridge i hi
  have missing := fit.offConnector i hi
  unfold s at *
  rw [gap]
  omega

theorem span (fit : Template n T L F H) (hi : i < n) : H i + i*g T ≤ H 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := forced_gap fit hi
    have c := ih (by omega)
    rw [Nat.succ_mul]
    omega

/-- Within this template, a fixed first row must exclude pairs on
    the station side. This condition fixes which side is oriented high. -/
theorem minimum (hn : 0 < n) (fit : Template n T L F H) : limit n T ≤ L := by
  have left := fit.above
  have e := fit.valid 0 hn
  have a := fit.valid (n-1) (by omega)
  have c := fit.below
  have p := span fit (show n-1 < n by omega)
  have width : (n-1)*g T + g T = n*g T := by
    rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have z := gap T
  unfold limit half
  unfold s at *
  omega

theorem attains (hn : 0 < n) (T : Nat) :
    Template n T (limit n T) (front n T) (rear n T) := by
  have z : g T = 2*(T+1) := rfl
  have y : s T = T+1 := rfl
  have e : limit n T = 2 * half n T - s T := rfl
  have p := room hn T
  constructor
  · intro i hi
    have a := room hi T
    unfold rear
    omega
  · intro i hi
    have a := room hi T
    rw [next] at a ⊢
    omega
  · intro i hi
    have a := room hi T
    unfold rear
    rw [next] at a ⊢
    omega
  · omega
  · unfold rear
    omega

theorem span_between (fit : Template n T L F H) (ij : i ≤ j) (hj : j < n) :
    H j + j*g T ≤ H i + i*g T := by
  induction j with
  | zero =>
    have iz : i = 0 := by omega
    rw [iz]; exact Nat.le_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with eq | lt
    · rw [eq]; exact Nat.le_refl _
    · have a := forced_gap fit hj
      have c := ih (by omega) (by omega)
      rw [Nat.succ_mul]
      omega

/-- Equality forces the entire second profile, even with the first
    profile left unspecified. -/
theorem rigid_heights (fit : Template n T (limit n T) F H) (hi : i < n) :
    H i = rear n T i := by
  have hn : 0 < n := by omega
  have e := fit.valid 0 hn
  have a := fit.valid (n-1) (by omega)
  have left := fit.above
  have c := fit.below
  have p := span fit hi
  have r := span_between fit (show i ≤ n-1 by omega) (by omega)
  have width : (n-1)*g T + g T = n*g T := by
    rw [← Nat.succ_mul,show (n-1).succ = n by omega]
  have z := gap T
  have y : s T = T+1 := rfl
  unfold rear front
  unfold limit at *
  unfold half at *
  omega

end Compact

end AxisGraph
