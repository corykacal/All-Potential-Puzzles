/-!
Weighted settings with slack in every meter (research/spaces/stable_diagrams.md).
Prepend proofs/ProjectionTrim.lean and check by lean -j1 --stdin.

A setting x uses a common positive denominator x.den. The horizontal
requirement is sum u_i ≥ p/q, with 1/4 < p/q < 1. A projection row
has weights w_i/D and allows extra variation cap/(D*E) above the fixed
baseline. The nominal face cutoff is b/D, in half-variation units.
D and E can vary by row. The stage list enumerates the stages once.

The sample model accounts for stage maxima and five ordered projected
visits. The geometry providing these visits, real continuity and the
sliding-maximum deformation of arbitrary paths are separate arguments.
-/

namespace StableRows

open ProjectionTrim (Weights Simplex Same total total_le total_const total_mul total_add
  support indicator uniform nonempty_support gap)

variable {I : Type} {xs : List I} {x y : Weights I} {s : I → Bool}
  {p q a c : Nat}

structure Row (I : Type) where
  w : I → Nat
  D : Nat
  E : Nat
  b : Nat
  cap : Nat
  den : 0 < D
  scale : 0 < E
  bound : ∀ i, w i ≤ D

def Safe (r : Row I) := 2*r.E*r.b < r.cap ∧ r.cap < 2*r.E*(r.b+1)

def Slack (p q : Nat) := q < 4*p ∧ p < q

variable {r : Row I} {rows : List (Row I)}

/-- Raise a row allowance by 1/(2D). An error strictly below 1/D
    in the actual projection cap leaves every support decision intact. -/
theorem error_iff (r : Row I) :
    Safe r ↔ gap r.cap ((2*r.b+1)*r.E) < r.E := by
  unfold Safe gap
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_right_comm 2 r.b r.E,
    Nat.mul_add, Nat.mul_one]
  omega

theorem nominal_safe (r : Row I) (nom : r.cap = (2*r.b+1)*r.E) : Safe r := by
  rw [error_iff, nom, gap]
  simpa using r.scale

/-- The x cap has the form 2(nM-p/q). An error less than 1/2
    about 2nM-1 suffices. Each tilted cap can vary independently. -/
theorem horizontal_error (err : 2 * gap (2*p) q < q) : Slack p q := by
  unfold gap at err
  unfold Slack
  omega

theorem integral_test (safe : Safe r) (k : Nat) :
    (2*r.E*k ≤ r.cap ↔ k ≤ r.b) ∧ (2*r.E*k < r.cap ↔ k ≤ r.b) := by
  unfold Safe at safe
  by_cases h : k ≤ r.b
  · have := Nat.mul_le_mul_left (2*r.E) h
    omega
  · have := Nat.mul_le_mul_left (2*r.E) (show r.b+1 ≤ k by omega)
    omega

def factor (xs : List I) := 4*xs.length

def activation (xs : List I) (x : Weights I) (i : I) :=
  min x.den (factor xs * x.num i)

def charge (xs : List I) (x : Weights I) (r : Row I) (i : I) :=
  r.w i * activation xs x i

def marked (r : Row I) (s : I → Bool) (i : I) := if s i then r.w i else 0

def Paid (xs : List I) (x : Weights I) (r : Row I) :=
  2*r.E * total xs (charge xs x r) ≤ r.cap*x.den

def Box (xs : List I) (x : Weights I) :=
  0 < x.den ∧ ∀ i ∈ xs, x.num i ≤ x.den

def Enough (xs : List I) (x : Weights I) (p q : Nat) :=
  p*x.den ≤ q*total xs x.num

def Region (xs : List I) (rows : List (Row I)) (p q : Nat) (x : Weights I) :=
  Box xs x ∧ Enough xs x p q ∧ ∀ r ∈ rows, Paid xs x r

def Face (xs : List I) (rows : List (Row I)) (s : I → Bool) :=
  (∃ i ∈ xs, s i = true) ∧ ∀ r ∈ rows, total xs (marked r s) ≤ r.b

def keep (xs : List I) (x : Weights I) (i : I) :=
  factor xs * x.num i - x.den

def trim (xs : List I) (x : Weights I) : Weights I :=
  ⟨keep xs x, total xs (keep xs x)⟩

theorem threshold (xs : List I) (x : Weights I) (i : I) :
    support (trim xs x) i = true ↔ x.den < factor xs * x.num i := by
  simp [support, trim, keep]
  omega

theorem mass_margin (xs : List I) (x : Weights I) :
    xs.length * (4*total xs x.num) ≤
      (trim xs x).den + xs.length*x.den := by
  have h : total xs (fun i => factor xs * x.num i) ≤
      total xs (fun i => keep xs x i + x.den) :=
    total_le (fun i _ => by unfold keep; omega)
  rw [total_mul,total_add,total_const,factor,Nat.mul_comm 4,Nat.mul_assoc] at h
  exact h

theorem retained (sl : Slack p q) (pos : 0 < x.den) (ok : Enough xs x p q) :
    0 < (trim xs x).den := by
  have lo := sl.1
  unfold Enough at ok
  have cmp := Nat.mul_lt_mul_of_pos_right lo pos
  rw [Nat.mul_assoc] at cmp
  have strict : x.den < 4*total xs x.num := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [Nat.mul_left_comm q 4]
    omega
  have n : 0 < xs.length := by
    cases xs with
    | nil => simp [total] at strict
    | cons => simp
  have := Nat.mul_lt_mul_of_pos_left strict n
  have := mass_margin xs x
  omega

theorem normalized (sl : Slack p q) (pos : 0 < x.den) (ok : Enough xs x p q) :
    Simplex xs (trim xs x) := ⟨retained sl pos ok, rfl⟩

theorem charge_bounds (xs : List I) (x : Weights I) (r : Row I) (i : I) :
    x.den * marked r (support (trim xs x)) i ≤ charge xs x r i ∧
      charge xs x r i ≤ x.den * marked r (support x) i := by
  constructor
  · by_cases h : support (trim xs x) i = true
    · have full := (threshold xs x i).mp h
      simp [charge, activation, marked, h, Nat.min_eq_left (Nat.le_of_lt full), Nat.mul_comm]
    · simp [marked, h]
  · by_cases h : 0 < x.num i
    · simp only [marked, support, decide_eq_true_eq, h, if_true, charge]
      rw [Nat.mul_comm x.den]
      exact Nat.mul_le_mul_left _ (Nat.min_le_left _ _)
    · simp [charge, activation, Nat.eq_zero_of_not_pos h]

theorem extract (safe : Safe r) (pos : 0 < x.den) (ok : Paid xs x r) :
    total xs (marked r (support (trim xs x))) ≤ r.b := by
  have h := total_le (xs := xs) (fun i _ => (charge_bounds xs x r i).1)
  rw [total_mul] at h
  apply (integral_test safe _).1.mp
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm x.den, Nat.mul_comm x.den r.cap]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) ok

theorem face_slack (safe : Safe r) (pos : 0 < x.den)
    (ok : total xs (marked r (support x)) ≤ r.b) :
    2*r.E * total xs (charge xs x r) < r.cap*x.den := by
  have h := total_le (xs := xs) (fun i _ => (charge_bounds xs x r i).2)
  rw [total_mul] at h
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (2*r.E) h)
  rw [Nat.mul_left_comm, Nat.mul_comm r.cap]
  exact Nat.mul_lt_mul_of_pos_left ((integral_test safe _).2.mpr ok) pos

theorem region_face (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (ok : Region xs rows p q x) :
    Face xs rows (support (trim xs x)) :=
  ⟨nonempty_support (normalized sl ok.1.1 ok.2.1),
    fun r mem => extract (safe r mem) ok.1.1 (ok.2.2 r mem)⟩

private theorem within {f : I → Nat} {i : I} (h : i ∈ xs) : f i ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons j js ih =>
    rw [total]
    rcases List.mem_cons.mp h with eq | tail
    · subst j; omega
    have := ih tail
    omega

theorem simplex_box (ok : Simplex xs x) : Box xs x := by
  refine ⟨ok.1,?_⟩
  intro i hi
  rw [← ok.2]
  exact within hi

/-- The entire realization of an allowed face has strict slack
    simultaneously, including at the untrimmed simplex vertices. -/
theorem simplex_slack (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (simplex : Simplex xs x) (ok : Face xs rows (support x)) :
    p*x.den < q*total xs x.num ∧
    ∀ r ∈ rows, 2*r.E * total xs (charge xs x r) < r.cap*x.den :=
  ⟨by rw [simplex.2]; exact Nat.mul_lt_mul_of_pos_right sl.2 simplex.1,
   fun r h => face_slack (safe r h) simplex.1 (ok.2 r h)⟩

theorem simplex_region (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (simplex : Simplex xs x) (ok : Face xs rows (support x)) :
    Region xs rows p q x := by
  obtain ⟨lo,hi⟩ := simplex_slack sl safe simplex ok
  exact ⟨simplex_box simplex,Nat.le_of_lt lo,fun r mem => Nat.le_of_lt (hi r mem)⟩

theorem uniform_data (active : ∃ i ∈ xs, s i = true) :
    Simplex xs (uniform xs s) ∧ support (uniform xs s) = s ∧
    (uniform xs s).den < factor xs := by
  obtain ⟨i,hi,yes⟩ := active
  have pos : 0 < total xs (indicator s) :=
    Nat.lt_of_lt_of_le (by simp [indicator,yes]) (within (f := indicator s) hi)
  have le : total xs (indicator s) ≤ total xs (fun _ => 1) :=
    total_le (fun i _ => by unfold indicator; split <;> omega)
  rw [total_const, Nat.mul_one] at le
  refine ⟨⟨pos,rfl⟩,?_,by unfold uniform factor; simp only; omega⟩
  funext i
  cases e : s i <;> simp [support,uniform,indicator,e]

/-- The uniform point on any nonempty support pays the exact face
    weight. No small residual activation can hide a forbidden support. -/
theorem canonical_activation (active : ∃ i ∈ xs, s i = true) (r : Row I) (i : I) :
    charge xs (uniform xs s) r i = (uniform xs s).den * marked r s i := by
  have h := (uniform_data active).2.2
  cases e : s i with
  | false => simp [charge,activation,marked,uniform,indicator,e]
  | true =>
    have eq : (uniform xs s).num i = 1 := by simp [uniform,indicator,e]
    simp [charge, activation, eq, marked, e, Nat.min_eq_left (Nat.le_of_lt h), Nat.mul_comm]

theorem canonical_payment (active : ∃ i ∈ xs, s i = true) (safe : Safe r) :
    Paid xs (uniform xs s) r ↔ total xs (marked r s) ≤ r.b := by
  have den := (uniform_data active).1.1
  have eq : charge xs (uniform xs s) r = fun i =>
      (uniform xs s).den * marked r s i := funext (canonical_activation active r)
  unfold Paid
  rw [eq,total_mul,Nat.mul_left_comm, Nat.mul_comm r.cap]
  exact ⟨fun h => (integral_test safe _).1.mp (Nat.le_of_mul_le_mul_left h den),
         fun h => Nat.mul_le_mul_left _ ((integral_test safe _).1.mpr h)⟩

theorem uniform_trim (active : ∃ i ∈ xs, s i = true) :
    support (trim xs (uniform xs s)) = s ∧
      Same (trim xs (uniform xs s)) (uniform xs s) := by
  have h := (uniform_data active).2.2
  let k := factor xs - (uniform xs s).den
  have pos : 0 < k := by dsimp only [k]; omega
  have eq : keep xs (uniform xs s) = fun i => k * indicator s i := by
    funext i
    cases e : s i <;> simp [keep,k,uniform,indicator,e]
  constructor
  · funext i
    cases e : s i <;> simp [support,trim,eq,indicator,e,pos]
  · intro i
    simp only [trim, eq, total_mul]
    simp only [uniform, Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm]

/-- Equality of whole families of supports, not just nonemptiness.
    The support is taken *after* strict trimming. -/
theorem supports_iff (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r) :
    (∃ x, Region xs rows p q x ∧ support (trim xs x) = s) ↔ Face xs rows s := by
  constructor
  · rintro ⟨x,ok,rfl⟩
    exact region_face sl safe ok
  · intro face
    obtain ⟨normal,supp,_⟩ := uniform_data face.1
    exact ⟨_,simplex_region sl safe normal (by rw [supp]; exact face),
      (uniform_trim face.1).1⟩

/-- Each revised row retains the old weights and cutoff, allowing
    independent changes of cap and error denominator. Rows may be dropped. -/
def Covered (old revised : List (Row I)) :=
  ∀ r ∈ revised, ∃ t ∈ old, r.w = t.w ∧ r.D = t.D ∧ r.b = t.b

theorem face_transfer {new : List (Row I)} (covers : Covered rows new)
    (ok : Face xs rows s) : Face xs new s := by
  refine ⟨ok.1,?_⟩
  intro r hr
  obtain ⟨t,ht,w,_,b⟩ := covers r hr
  have eq : marked r s = marked t s := by unfold marked; rw [w]
  rw [eq,b]
  exact ok.2 t ht

theorem stable_transfer {new : List (Row I)} {p' q' : Nat}
    (sl : Slack p q) (sl' : Slack p' q')
    (safe : ∀ r ∈ rows, Safe r) (safe' : ∀ r ∈ new, Safe r)
    (covers : Covered rows new) (ok : Region xs rows p q x) :
    Region xs new p' q' (trim xs x) ∧
      p'*(trim xs x).den < q'*total xs (trim xs x).num ∧
      ∀ r ∈ new, 2*r.E*total xs (charge xs (trim xs x) r) < r.cap*(trim xs x).den := by
  have norm := normalized sl ok.1.1 ok.2.1
  have face := face_transfer covers (region_face sl safe ok)
  exact ⟨simplex_region sl' safe' norm face, simplex_slack sl' safe' norm face⟩

theorem same_supports {new : List (Row I)} {p' q' : Nat}
    (sl : Slack p q) (sl' : Slack p' q')
    (safe : ∀ r ∈ rows, Safe r) (safe' : ∀ r ∈ new, Safe r)
    (forth : Covered rows new) (back : Covered new rows) :
    (∃ x, Region xs rows p q x ∧ support (trim xs x) = s) ↔
      ∃ y, Region xs new p' q' y ∧ support (trim xs y) = s := by
  rw [supports_iff sl safe, supports_iff sl' safe']
  exact ⟨face_transfer forth, face_transfer back⟩

/-- Convex interpolation with parameter c/(a+c). -/
def blend (x y : Weights I) (a c : Nat) : Weights I :=
  ⟨fun i => a*y.den*x.num i + c*x.den*y.num i, (a+c)*y.den*x.den⟩

theorem endpoints (x y : Weights I) :
    Same (blend x y 1 0) x ∧ Same (blend x y 0 1) y := by
  constructor <;> intro i <;>
    simp [blend,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem blend_mass (xs : List I) (x y : Weights I) (a c : Nat) :
    total xs (blend x y a c).num =
      a*y.den*total xs x.num + c*x.den*total xs y.num := by
  simp only [blend,total_add,total_mul]

theorem blend_box (bx : Box xs x) (by' : Box xs y) (pos : 0 < a+c) :
    Box xs (blend x y a c) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos pos by'.1) bx.1,?_⟩
  intro i hi
  have both := Nat.add_le_add (Nat.mul_le_mul_left (a*y.den) (bx.2 i hi))
    (Nat.mul_le_mul_left (c*x.den) (by'.2 i hi))
  simpa only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using both

theorem blend_enough (hx : Enough xs x p q) (hy : Enough xs y p q) (a c : Nat) :
    Enough xs (blend x y a c) p q := by
  have both := Nat.add_le_add (Nat.mul_le_mul_left (a*y.den) hx)
    (Nat.mul_le_mul_left (c*x.den) hy)
  unfold Enough
  rw [blend_mass]
  simpa only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,
    Nat.mul_left_comm,Nat.mul_comm] using both

theorem blend_simplex (hx : Simplex xs x) (hy : Simplex xs y) (pos : 0 < a+c) :
    Simplex xs (blend x y a c) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos pos hy.1) hx.1,?_⟩
  rw [blend_mass,hx.2,hy.2]
  simp only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- More generally the target can decrease any unsaturated coordinate.
    A saturated coordinate can change freely. This rule does not depend
    on the list of rows. -/
def NoRise (xs : List I) (x y : Weights I) :=
  ∀ i ∈ xs, x.den ≤ factor xs*x.num i ∨ y.num i*x.den ≤ x.num i*y.den

theorem trim_rule (xs : List I) (x : Weights I) : NoRise xs x (trim xs x) := by
  intro i _
  by_cases high : x.den ≤ factor xs*x.num i
  · exact Or.inl high
  · have h : (trim xs x).num i = 0 := Nat.sub_eq_zero_of_le (by omega)
    exact Or.inr (by rw [h,Nat.zero_mul]; omega)

theorem blend_activation (rule : NoRise xs x y) (a c : Nat) {i : I} (hi : i ∈ xs) :
    activation xs (blend x y a c) i ≤ (a+c)*y.den*activation xs x i := by
  unfold activation
  rcases rule i hi with full | smaller
  · rw [Nat.min_eq_left full]
    exact Nat.min_le_left _ _
  by_cases full : x.den ≤ factor xs*x.num i
  · rw [Nat.min_eq_left full]
    exact Nat.min_le_left _ _
  rw [Nat.min_eq_right (show factor xs*x.num i ≤ x.den by omega)]
  apply Nat.le_trans (Nat.min_le_right _ _)
  have le := Nat.add_le_add_left (Nat.mul_le_mul_left c smaller) (a*y.den*x.num i)
  have bound : (blend x y a c).num i ≤ (a+c)*y.den*x.num i := by
    simpa only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using le
  rw [Nat.mul_left_comm ((a+c)*y.den)]
  exact Nat.mul_le_mul_left _ bound

theorem blend_paid (rule : NoRise xs x y) (ok : Paid xs x r) (a c : Nat) :
    Paid xs (blend x y a c) r := by
  have le : total xs (charge xs (blend x y a c) r) ≤
      total xs (fun i => (a+c)*y.den * charge xs x r i) := by
    apply total_le
    intro i hi
    unfold charge
    rw [Nat.mul_left_comm ((a+c)*y.den)]
    exact Nat.mul_le_mul_left _ (blend_activation rule a c hi)
  rw [total_mul] at le
  unfold Paid
  apply Nat.le_trans (Nat.mul_le_mul_left _ le)
  rw [Nat.mul_left_comm (2*r.E)]
  change _ ≤ r.cap * ((a+c)*y.den*x.den)
  rw [Nat.mul_left_comm r.cap]
  exact Nat.mul_le_mul_left _ ok

theorem segment (sl : Slack p q) (ok : Region xs rows p q x) (pos : 0 < a+c) :
    Region xs rows p q (blend x (trim xs x) a c) := by
  have norm := normalized sl ok.1.1 ok.2.1
  have enough : Enough xs (trim xs x) p q := by
    unfold Enough
    rw [norm.2]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt sl.2)
  exact ⟨blend_box ok.1 (simplex_box norm) pos,blend_enough ok.2.1 enough a c,
    fun r hr => blend_paid (trim_rule xs x) (ok.2.2 r hr) a c⟩

theorem support_shrinks (xs : List I) (x : Weights I) (a c : Nat) (i : I)
    (live : support (blend x (trim xs x) a c) i = true) :
    support x i = true := by
  by_cases h : x.num i = 0
  · simp [support, blend, trim, keep, h] at live
  · simp [support]; omega

theorem segment_on_face (norm : Simplex xs x) (face : Face xs rows (support x))
    (pos : 0 < a+c) :
    Simplex xs (blend x (trim xs x) a c) ∧
      Face xs rows (support (blend x (trim xs x) a c)) := by
  have keepSimple := normalized (p := 1) (q := 2) (by unfold Slack; omega)
    norm.1 (show Enough xs x 1 2 by unfold Enough; rw [norm.2]; omega)
  have both := blend_simplex norm keepSimple pos
  refine ⟨both,nonempty_support both,?_⟩
  intro r hr
  apply Nat.le_trans _ (face.2 r hr)
  apply total_le
  intro i _
  unfold marked
  split
  · next live => exact Nat.le_of_eq (if_pos (support_shrinks xs x a c i live)).symm
  · exact Nat.zero_le _

/-! Extraction from x peaks. The scale h clears the positions and
    M*h is the top of each strip. Between peaks a zero visit forces
    at least twice the sum of peaks in horizontal variation. -/

variable {M h : Nat} {X : I → Nat}

def Range (xs : List I) (M h : Nat) (X : I → Nat) :=
  0 < h ∧ ∀ i ∈ xs, X i ≤ M*h ∧ M*h ≤ X i + h

def settings (M h : Nat) (X : I → Nat) : Weights I :=
  ⟨fun i => M*h - X i, h⟩

def horizontal (xs : List I) (M h p q : Nat) (X : I → Nat) :=
  q * (2*total xs X) + 2*(p*h) ≤ 2*(q*(xs.length*(M*h)))

theorem settings_box (ok : Range xs M h X) : Box xs (settings M h X) := by
  refine ⟨ok.1,?_⟩
  intro i hi
  have := ok.2 i hi
  simp only [settings]
  omega

theorem horizontal_iff (ok : Range xs M h X) (p q : Nat) :
    horizontal xs M h p q X ↔ Enough xs (settings M h X) p q := by
  have both : total xs X + total xs (settings M h X).num = xs.length*(M*h) := by
    rw [← total_add, ← total_const]
    have eq : ∀ i ∈ xs, X i + (settings M h X).num i = M*h := by
      intro i hi
      simp only [settings]
      have := ok.2 i hi
      omega
    exact Nat.le_antisymm (total_le (fun i hi => Nat.le_of_eq (eq i hi)))
      (total_le (fun i hi => Nat.le_of_eq (eq i hi).symm))
  unfold horizontal Enough
  rw [← both, Nat.mul_add, Nat.mul_left_comm q 2]
  change _ ↔ p*h ≤ _
  omega

def peaks (M : Nat) (x : Weights I) (i : I) := M*x.den - x.num i

theorem peaks_exact (big : 1 ≤ M) (box : Box xs x) :
    Range xs M x.den (peaks M x) ∧
      ∀ i ∈ xs, (settings M x.den (peaks M x)).num i = x.num i := by
  have hi := Nat.le_mul_of_pos_left x.den big
  constructor
  · refine ⟨box.1,?_⟩
    intro i mem
    have := box.2 i mem
    unfold peaks
    omega
  · intro i mem
    have := box.2 i mem
    simp only [settings,peaks]
    omega

/-! Ordered observations for one projection on a stage. The origin
    is translated to the baseline of its selected slot. The five
    readings need not be monotone or be taken on the first crossing. -/

structure Sample where
  start : Int
  entry : Int
  peak : Int
  exit : Int
  finish : Int

def jump (x y : Int) := (x-y).natAbs

def travel (v : Sample) :=
  jump v.start v.entry + jump v.entry v.peak + jump v.peak v.exit + jump v.exit v.finish

def Meets (v : Sample) (L R k : Nat) :=
  (L : Int) ≤ v.start ∧ v.entry ≤ 0 ∧ (k : Int) ≤ v.peak ∧
    v.exit ≤ 0 ∧ (R : Int) ≤ v.finish

def witness (L R k : Nat) : Sample := ⟨L,0,k,0,R⟩

theorem signed_samples {v : Sample} {L R k : Nat} (ok : Meets v L R k) :
    L+R+2*k ≤ travel v := by
  unfold travel jump
  unfold Meets at ok
  omega

theorem witness_exact (L R k : Nat) :
    Meets (witness L R k) L R k ∧ travel (witness L R k) = L+R+2*k := by
  simp [Meets,travel,jump,witness]
  omega

def Samples (xs : List I) (x : Weights I) (r : Row I) (L R : Nat) (v : I → Sample) :=
  ∀ i ∈ xs, Meets (v i) (L*(r.D*x.den)) (R*(r.D*x.den)) (charge xs x r i)

def observed (xs : List I) (r : Row I) (h L R : Nat) (v : I → Sample) :=
  r.E * total xs (fun i => travel (v i)) ≤
    r.E * (xs.length*((L+R)*(r.D*h))) + r.cap*h

def canonical (xs : List I) (x : Weights I) (r : Row I) (L R : Nat) (i : I) :=
  witness (L*(r.D*x.den)) (R*(r.D*x.den)) (charge xs x r i)

variable {L R : Nat} {v : I → Sample}

theorem projection_lower (ok : Samples xs x r L R v) :
    xs.length*((L+R)*(r.D*x.den)) + 2*total xs (charge xs x r) ≤
      total xs (fun i => travel (v i)) := by
  rw [Nat.add_mul, ← total_const, ← total_mul, ← total_add]
  exact total_le (fun i hi => signed_samples (ok i hi))

theorem projection_paid (ok : Samples xs x r L R v)
    (cap : observed xs r x.den L R v) : Paid xs x r := by
  have h := Nat.mul_le_mul_left r.E (projection_lower ok)
  rw [Nat.mul_add, Nat.mul_left_comm r.E 2, ← Nat.mul_assoc 2 r.E] at h
  unfold observed at cap
  unfold Paid
  omega

theorem canonical_samples (xs : List I) (x : Weights I) (r : Row I) (L R : Nat) :
    Samples xs x r L R (canonical xs x r L R) :=
  fun _ _ => (witness_exact _ _ _).1

theorem canonical_cost (xs : List I) (x : Weights I) (r : Row I) (L R : Nat) :
    total xs (fun i => travel (canonical xs x r L R i)) =
      xs.length*((L+R)*(r.D*x.den)) + 2*total xs (charge xs x r) := by
  have eq : (fun i => travel (canonical xs x r L R i)) =
      fun i => L*(r.D*x.den)+R*(r.D*x.den)+2*charge xs x r i :=
    funext (fun _ => (witness_exact _ _ _).2)
  rw [eq,total_add,total_const,total_mul,Nat.add_mul]

theorem canonical_iff (xs : List I) (x : Weights I) (r : Row I) (L R : Nat) :
    observed xs r x.den L R (canonical xs x r L R) ↔ Paid xs x r := by
  unfold observed Paid
  rw [canonical_cost, Nat.mul_add, Nat.mul_left_comm r.E 2, ← Nat.mul_assoc 2 r.E]
  omega

/-- The readings share the stage maxima X. Values in the individual
    sample tables need not be measured at the same times. -/
structure Observations (xs : List I) (rows : List (Row I)) (M p q : Nat)
    (left right : Row I → Nat) (h : Nat) (X : I → Nat) (table : Row I → I → Sample) : Prop where
  peaks_ok : Range xs M h X
  horizontal_ok : horizontal xs M h p q X
  samples : ∀ r ∈ rows, Samples xs (settings M h X) r (left r) (right r) (table r)
  limits : ∀ r ∈ rows, observed xs r h (left r) (right r) (table r)

variable {left right : Row I → Nat} {table : Row I → I → Sample}

theorem observe_region (ok : Observations xs rows M p q left right h X table) :
    Region xs rows p q (settings M h X) :=
  ⟨settings_box ok.peaks_ok, (horizontal_iff ok.peaks_ok p q).mp ok.horizontal_ok,
    fun r hr => projection_paid (ok.samples r hr) (ok.limits r hr)⟩

theorem observe_face (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (ok : Observations xs rows M p q left right h X table) :
    Face xs rows (support (trim xs (settings M h X))) :=
  region_face sl safe (observe_region ok)

/-- Every feasible setting has an exact table. Completeness means
    that every coordinate is represented in the stage list. -/
theorem realize (complete : ∀ i, i ∈ xs) (big : 1 ≤ M) (ok : Region xs rows p q x)
    (left right : Row I → Nat) :
    settings M x.den (peaks M x) = x ∧
    Observations xs rows M p q left right x.den (peaks M x)
      (fun r => canonical xs x r (left r) (right r)) := by
  obtain ⟨range,eq⟩ := peaks_exact big ok.1
  have exactX : settings M x.den (peaks M x) = x := by
    have nums := funext (fun i => eq i (complete i))
    cases x
    simp only [settings,peaks] at nums ⊢
    rw [nums]
  refine ⟨exactX,range,?_,?_,?_⟩
  · rw [horizontal_iff range p q, exactX]
    exact ok.2.1
  · intro r _
    rw [exactX]
    exact canonical_samples _ _ _ _ _
  · intro r hr
    exact (canonical_iff _ _ _ _ _).mpr (ok.2.2 r hr)

/-- Simultaneous support equality from the observation inequalities
    alone, with a single explicit set of weights witnessing each face. -/
theorem observations_iff (complete : ∀ i, i ∈ xs) (big : 1 ≤ M)
    (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r) (left right : Row I → Nat) :
    (∃ h X table, Observations xs rows M p q left right h X table ∧
      support (trim xs (settings M h X)) = s) ↔ Face xs rows s := by
  constructor
  · rintro ⟨h,X,table,ok,rfl⟩
    exact observe_face sl safe ok
  · intro face
    obtain ⟨x,ok,eq⟩ := (supports_iff sl safe).mpr face
    obtain ⟨idX,data⟩ := realize complete big ok left right
    exact ⟨_,_,_,data,by rw [idX,eq]⟩

/-- The slot offset increases a rise by k and decreases the
    second half by k. Target and nontarget projections differ.
    This version uses two entire half-slots, not a plateau. -/
def tent (s t h k : Nat) := gap (s*h+k) (t*h) + gap (s*h) (t*h+k)

theorem tent_variation (s t : Nat) {k : Nat} (small : k ≤ h) :
    tent s t h k = if s = t then 2*k else 2*h*gap s t := by
  by_cases eq : s = t
  · subst t
    rw [if_pos rfl]
    unfold tent gap
    omega
  rw [if_neg eq, Nat.mul_assoc]
  unfold tent gap
  rcases Nat.lt_or_ge s t with lo | hi
  · have le := Nat.mul_le_mul_right h lo
    rw [Nat.succ_mul] at le
    rw [Nat.sub_eq_zero_of_le (by omega : s ≤ t), Nat.zero_add, Nat.mul_sub_left_distrib,
      Nat.mul_comm h t,Nat.mul_comm h s]
    omega
  · have le := Nat.mul_le_mul_right h (show t+1 ≤ s by omega)
    rw [Nat.succ_mul] at le
    rw [Nat.sub_eq_zero_of_le hi,Nat.add_zero,Nat.mul_sub_left_distrib,
      Nat.mul_comm h t,Nat.mul_comm h s]
    omega

theorem weighted_tent (xs : List I) (x : Weights I) (r : Row I) (i : I) (s t : Nat) :
    tent s t (r.D*x.den) (charge xs x r i) =
      if s = t then 2*charge xs x r i else 2*(r.D*x.den)*gap s t :=
  tent_variation s t (Nat.mul_le_mul (r.bound i) (Nat.min_le_left _ _))

/-! Exact classification of all three supports.

    F is the support after trimming (> δ), G the fully activated set
    (≥ δ), H the raw support (> 0). A full face must be affordable,
    but arbitrarily many other stages may have tiny positive settings.
    A positive row margin is precisely what allows those partial charges
    in the construction below. -/

def full (xs : List I) (x : Weights I) (i : I) :=
  decide (x.den ≤ factor xs * x.num i)

def Included (F G : I → Bool) := ∀ i, F i = true → G i = true

structure Flag (xs : List I) (rows : List (Row I)) (F G H : I → Bool) : Prop where
  nonempty : ∃ i ∈ xs, F i = true
  first : Included F G
  second : Included G H
  affordable : Face xs rows G

theorem full_face (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (ok : Region xs rows p q x) :
    Flag xs rows (support (trim xs x)) (full xs x) (support x) := by
  have active := (region_face sl safe ok).1
  have first : Included (support (trim xs x)) (full xs x) := by
    intro i h
    exact decide_eq_true (Nat.le_of_lt ((threshold xs x i).mp h))
  obtain ⟨j,hj,live⟩ := active
  refine ⟨⟨j,hj,live⟩,first,?_,⟨j,hj,first j live⟩,?_⟩
  · intro i hi
    have := ok.1.1
    simp only [full, decide_eq_true_eq] at hi
    by_cases z : x.num i = 0
    · rw [z,Nat.mul_zero] at hi
      omega
    simp [support]; omega
  · intro r hr
    have low : total xs (fun i => x.den * marked r (full xs x) i) ≤
        total xs (charge xs x r) := by
      apply total_le
      intro i _
      by_cases hit : x.den ≤ factor xs*x.num i
      · simp [charge,activation,marked,full,hit,Nat.min_eq_left hit,Nat.mul_comm]
      · simp [marked,full,hit]
    rw [total_mul] at low
    apply (integral_test (safe r hr) _).1.mp
    apply Nat.le_of_mul_le_mul_left _ ok.1.1
    rw [Nat.mul_left_comm x.den, Nat.mul_comm x.den r.cap]
    exact Nat.le_trans (Nat.mul_le_mul_left _ low) (ok.2.2 r hr)

variable {F G H : I → Bool} {Z : Nat}

/-- Set F to one, G minus F exactly to δ, and H minus G to δ/Z. -/
def levels (xs : List I) (F G H : I → Bool) (Z : Nat) : Weights I :=
  ⟨fun i => if F i then factor xs*Z else if G i then Z else if H i then 1 else 0,
    factor xs*Z⟩

private theorem factors (flag : Flag xs rows F G H) (large : 1 < Z) :
    1 < factor xs ∧ Z < factor xs*Z ∧
      factor xs < factor xs*Z ∧ factor xs*Z < factor xs*(factor xs*Z) := by
  obtain ⟨i,hi,_⟩ := flag.nonempty
  have len := List.length_pos_of_mem hi
  have f : 1 < factor xs := by unfold factor; omega
  have x := Nat.mul_lt_mul_of_pos_right f (show 0 < Z by omega)
  have y := Nat.mul_lt_mul_of_pos_left large (show 0 < factor xs by omega)
  rw [Nat.one_mul] at x
  rw [Nat.mul_one] at y
  have z := Nat.mul_lt_mul_of_pos_right f (show 0 < factor xs*Z by omega)
  rw [Nat.one_mul] at z
  exact ⟨f,x,y,z⟩

theorem levels_support (flag : Flag xs rows F G H) (large : 1 < Z) :
    let x := levels xs F G H Z
    support (trim xs x) = F ∧ full xs x = G ∧ support x = H := by
  obtain ⟨_,x,y,z⟩ := factors flag large
  have point (i : I) :
      support (trim xs (levels xs F G H Z)) i = F i ∧
      full xs (levels xs F G H Z) i = G i ∧ support (levels xs F G H Z) i = H i := by
    by_cases a : F i = true
    · have b := flag.first i a
      have c := flag.second i b
      simp [support,trim,keep,full,levels,a,b,c]
      omega
    by_cases b : G i = true
    · have c := flag.second i b
      simp [support,trim,keep,full,levels,a,b,c]
      omega
    by_cases c : H i = true <;>
      simp [support,trim,keep,full,levels,a,b,c] <;> omega
  exact ⟨funext (fun i => (point i).1), funext (fun i => (point i).2.1),
         funext (fun i => (point i).2.2)⟩

theorem levels_capacity (flag : Flag xs rows F G H) (large : 1 < Z) (sl : Slack p q) :
    let x := levels xs F G H Z
    Box xs x ∧ p*x.den < q*total xs x.num := by
  obtain ⟨_,x,_,_⟩ := factors flag large
  have pos : 0 < factor xs*Z := by omega
  refine ⟨⟨pos,?_⟩,?_⟩
  · intro i _
    simp only [levels]
    split
    · omega
    · split
      · omega
      · split <;> omega
  · obtain ⟨i,hi,active⟩ := flag.nonempty
    have hi' := within (f := (levels xs F G H Z).num) hi
    have eq : (levels xs F G H Z).num i = factor xs*Z := by simp [levels,active]
    rw [eq] at hi'
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right sl.2 pos)
      (Nat.mul_le_mul_left _ hi')

theorem levels_activation (flag : Flag xs rows F G H) (large : 1 < Z) (i : I) :
    activation xs (levels xs F G H Z) i =
      if G i then factor xs*Z else if H i then factor xs else 0 := by
  obtain ⟨_,_,low,high⟩ := factors flag large
  by_cases a : F i = true
  · simp [activation,levels,a,flag.first i a,Nat.min_eq_left (Nat.le_of_lt high)]
  by_cases b : G i = true
  · simp [activation,levels,a,b]
  by_cases c : H i = true <;>
    simp [activation,levels,a,b,c,Nat.min_eq_right (Nat.le_of_lt low)]

def tail (r : Row I) (G H : I → Bool) (i : I) :=
  if G i then 0 else if H i then r.w i else 0

/-- Exact contribution of the partially activated stages for a chosen Z. -/
theorem levels_cost (flag : Flag xs rows F G H) (large : 1 < Z) (r : Row I) :
    total xs (charge xs (levels xs F G H Z) r) =
      (factor xs*Z) * total xs (marked r G) + factor xs * total xs (tail r G H) := by
  have eq : charge xs (levels xs F G H Z) r =
      fun i => (factor xs*Z)*marked r G i + factor xs*tail r G H i := by
    funext i
    rw [charge,levels_activation flag large]
    cases a : G i <;> cases b : H i <;> simp [marked,tail,a,b,Nat.mul_comm]
  rw [eq,total_add,total_mul,total_mul]

/-- One common Z absorbs every row's leakage. The extra 2 avoids the
    degenerate case Z=1 even for empty lists or zero weights. -/
def reserve (xs : List I) (rows : List (Row I)) :=
  2 + total rows (fun r => 2*r.E * total xs r.w)

theorem levels_slack (flag : Flag xs rows F G H) (safe : ∀ r ∈ rows, Safe r)
    (room : reserve xs rows ≤ Z) (mem : r ∈ rows) :
    2*r.E * total xs (charge xs (levels xs F G H Z) r) <
      r.cap * (levels xs F G H Z).den := by
  unfold reserve at room
  have large : 1 < Z := by omega
  have f := (factors flag large).1
  have le : total xs (tail r G H) ≤ total xs r.w := by
    apply total_le
    intro i _
    unfold tail
    cases G i <;> cases H i <;> simp
  have bound := Nat.mul_le_mul_left (2*r.E) le
  have part := within (f := fun t : Row I => 2*t.E * total xs t.w) mem
  change 2*r.E * total xs r.w ≤ _ at part
  have small : 2*r.E * total xs (tail r G H) < Z := by omega
  have pay := (integral_test (safe r mem) _).2.mpr (flag.affordable.2 r mem)
  have base := Nat.mul_le_mul_left (factor xs*Z) pay
  rw [Nat.mul_succ] at base
  have extra := Nat.mul_lt_mul_of_pos_left small (show 0 < factor xs by omega)
  rw [levels_cost flag large, Nat.mul_add, Nat.mul_left_comm (2*r.E) (factor xs*Z),
    Nat.mul_left_comm (2*r.E) (factor xs)]
  change _ < r.cap * (factor xs * Z)
  rw [Nat.mul_comm r.cap]
  omega

theorem levels_region (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (flag : Flag xs rows F G H) (room : reserve xs rows ≤ Z) :
    Region xs rows p q (levels xs F G H Z) := by
  have large : 1 < Z := by unfold reserve at room; omega
  obtain ⟨box,lo⟩ := levels_capacity flag large sl
  exact ⟨box,Nat.le_of_lt lo,fun _ mem => Nat.le_of_lt (levels_slack flag safe room mem)⟩

theorem flags_iff (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r) :
    (∃ x, Region xs rows p q x ∧ support (trim xs x) = F ∧
      full xs x = G ∧ support x = H) ↔ Flag xs rows F G H := by
  constructor
  · rintro ⟨x,ok,rfl,rfl,rfl⟩
    exact full_face sl safe ok
  · intro ok
    have large : 1 < reserve xs rows := by unfold reserve; omega
    exact ⟨_, levels_region sl safe ok (Nat.le_refl _), levels_support ok large⟩

/-! A common description of the boundaries of the setting strata.
    F may shrink, G may grow, H may shrink. Along any open segment
    from the original setting to a feasible boundary setting, all
    charges interpolate linearly and the original flag persists.
    In particular each fiber of a fixed flag is convex. -/

structure Boundary (xs : List I) (x y : Weights I) : Prop where
  upper : Included (support (trim xs y)) (support (trim xs x))
  equal : Included (full xs x) (full xs y)
  raw : Included (support y) (support x)

private theorem minimum_mix {X Y u v k l : Nat} (pos : 0 < k)
    (sat : X ≤ u → Y ≤ v) (low : u ≤ X → v ≤ Y) :
    min (k*X+l*Y) (k*u+l*v) = k*min X u + l*min Y v ∧
    (k*X+l*Y ≤ k*u+l*v ↔ X ≤ u) ∧ (k*X+l*Y < k*u+l*v ↔ X < u) := by
  by_cases less : u < X
  · have other := low (by omega)
    have onLeft := Nat.mul_lt_mul_of_pos_left less pos
    have onRight := Nat.mul_le_mul_left l other
    rw [Nat.min_eq_right (show u ≤ X by omega), Nat.min_eq_right other]
    omega
  have other := sat (by omega)
  have onRight := Nat.mul_le_mul_left l other
  rw [Nat.min_eq_left (show X ≤ u by omega), Nat.min_eq_left other]
  by_cases more : X < u
  · have onLeft := Nat.mul_lt_mul_of_pos_left more pos
    omega
  have same := low (by omega)
  rw [show X = u by omega, show Y = v by omega]
  omega

theorem activation_affine (bd : Boundary xs x y) (pos : 0 < a)
    (hy : 0 < y.den) (c : Nat) (i : I) :
    activation xs (blend x y a c) i =
      a*y.den*activation xs x i + c*x.den*activation xs y i ∧
    (full xs (blend x y a c) i = true ↔ full xs x i = true) ∧
    (support (trim xs (blend x y a c)) i = true ↔ support (trim xs x) i = true) := by
  have sat : x.den ≤ factor xs*x.num i → y.den ≤ factor xs*y.num i := by
    simpa [full] using bd.equal i
  have low : factor xs*x.num i ≤ x.den → factor xs*y.num i ≤ y.den := by
    have h := bd.upper i
    rw [threshold,threshold] at h
    omega
  have h := minimum_mix (l := c*x.den) (Nat.mul_pos pos hy) sat low
  have den : (blend x y a c).den = a*y.den*x.den+c*x.den*y.den := by
    simp only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  have num : factor xs*(blend x y a c).num i =
      a*y.den*(factor xs*x.num i)+c*x.den*(factor xs*y.num i) := by
    simp only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  rw [threshold,threshold]
  simp only [activation,full,decide_eq_true_eq,den,num]
  exact h

theorem boundary_supports (bd : Boundary xs x y) (pos : 0 < a)
    (hy : 0 < y.den) (c : Nat) :
    let z := blend x y a c
    support (trim xs z) = support (trim xs x) ∧ full xs z = full xs x ∧
      support z = support x := by
  have eqBool : ∀ {b d : Bool}, (b = true ↔ d = true) → b = d := by
    intro b d h
    cases b <;> cases d <;> simp_all
  refine ⟨funext (fun i => eqBool (activation_affine bd pos hy c i).2.2),
    funext (fun i => eqBool (activation_affine bd pos hy c i).2.1), ?_⟩
  funext i
  apply eqBool
  have raw := bd.raw i
  simp only [support,decide_eq_true_eq,blend] at raw ⊢
  by_cases active : 0 < x.num i
  · have rise := Nat.mul_pos (Nat.mul_pos pos hy) active
    omega
  have low : y.num i = 0 := by omega
  simp [low,Nat.eq_zero_of_not_pos active]

theorem charge_affine (bd : Boundary xs x y) (pos : 0 < a) (hy : 0 < y.den)
    (c : Nat) (r : Row I) :
    total xs (charge xs (blend x y a c) r) =
      a*y.den*total xs (charge xs x r) + c*x.den*total xs (charge xs y r) := by
  have eq : charge xs (blend x y a c) r =
      fun i => a*y.den*charge xs x r i + c*x.den*charge xs y r i := by
    funext i
    unfold charge
    rw [(activation_affine bd pos hy c i).1, Nat.mul_add,
      Nat.mul_left_comm (r.w i) (a*y.den), Nat.mul_left_comm (r.w i) (c*x.den)]
  rw [eq,total_add,total_mul,total_mul]

theorem boundary_region (bd : Boundary xs x y) (pos : 0 < a)
    (hx : Region xs rows p q x) (hy : Region xs rows p q y) (c : Nat) :
    Region xs rows p q (blend x y a c) := by
  refine ⟨blend_box hx.1 hy.1 (by omega),
    blend_enough hx.2.1 hy.2.1 a c,?_⟩
  intro r hr
  have bounds := Nat.add_le_add (Nat.mul_le_mul_left (a*y.den) (hx.2.2 r hr))
    (Nat.mul_le_mul_left (c*x.den) (hy.2.2 r hr))
  unfold Paid
  rw [charge_affine bd pos hy.1.1]
  simpa only [blend,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
    using bounds

def Stratum (xs : List I) (rows : List (Row I)) (p q : Nat)
    (F G H : I → Bool) (x : Weights I) :=
  Region xs rows p q x ∧ support (trim xs x) = F ∧ full xs x = G ∧ support x = H

theorem stratum_segment {F' G' H' : I → Bool} (orig : Stratum xs rows p q F G H x)
    (dest : Stratum xs rows p q F' G' H' y)
    (lo : Included F' F) (hi : Included G G') (raw : Included H' H)
    (pos : 0 < a) (c : Nat) : Stratum xs rows p q F G H (blend x y a c) := by
  obtain ⟨hx,rfl,rfl,rfl⟩ := orig
  obtain ⟨hy,rfl,rfl,rfl⟩ := dest
  have bd : Boundary xs x y := ⟨lo,hi,raw⟩
  exact ⟨boundary_region bd pos hx hy c,boundary_supports bd pos hy.1.1 c⟩

theorem stratum_convex (hx : Stratum xs rows p q F G H x)
    (hy : Stratum xs rows p q F G H y) (pos : 0 < a+c) :
    Stratum xs rows p q F G H (blend x y a c) := by
  by_cases yes : 0 < a
  · exact stratum_segment hx hy (fun _ h => h) (fun _ h => h) (fun _ h => h) yes c
  have other : 0 < c := by omega
  have swap : blend x y a c = blend y x c a := by
    unfold blend
    simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm]
  rw [swap]
  exact stratum_segment hy hx (fun _ h => h) (fun _ h => h) (fun _ h => h) other a

/-- One finite test for the side from which a boundary is approached.
    The test weight depends on the endpoint denominator and stage
    count only. It does not inspect any row weights or error margins. -/
def nearWeight (xs : List I) (y : Weights I) := (factor xs + 1)*y.den + 1

def SameFlag (xs : List I) (x y : Weights I) :=
  support (trim xs x) = support (trim xs y) ∧ full xs x = full xs y ∧ support x = support y

private theorem scalar_test {A X Y u v : Nat} (xp : 0 < X)
    (box : u ≤ X) (k : Nat) (large : (A+1)*Y < k)
    (strict : X < A*u ↔ Y*X+k*X*Y < Y*(A*u)+k*X*(A*v))
    (weak : X ≤ A*u ↔ Y*X+k*X*Y ≤ Y*(A*u)+k*X*(A*v)) :
    (Y < A*v → X < A*u) ∧ (X ≤ A*u → Y ≤ A*v) := by
  have far := Nat.mul_lt_mul_of_pos_right large xp
  rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_right_comm A Y X, Nat.mul_comm (A*X) Y] at far
  have here := Nat.mul_le_mul_left Y (Nat.mul_le_mul_left A box)
  constructor
  · intro hi
    apply strict.mpr
    have step := Nat.mul_le_mul_left (k*X) hi
    rw [Nat.mul_succ] at step
    omega
  · intro sat
    have inf := weak.mp sat
    by_cases f : A*v < Y
    · have step := Nat.mul_le_mul_left (k*X) f
      rw [Nat.mul_succ] at step
      omega
    · omega

theorem boundary_test (complete : ∀ i, i ∈ xs) (box : Box xs x) (yp : 0 < y.den) :
    Boundary xs x y ↔ SameFlag xs x (blend x y 1 (nearWeight xs y)) := by
  constructor
  · intro bd
    obtain ⟨a,b,c⟩ := boundary_supports bd (show 0 < 1 by decide) yp (nearWeight xs y)
    exact ⟨a.symm,b.symm,c.symm⟩
  · rintro ⟨above,atLeast,raw⟩
    let k := nearWeight xs y
    have big : (factor xs + 1)*y.den < k := Nat.lt_succ_self _
    have den : (blend x y 1 k).den = y.den*x.den+k*x.den*y.den := by
      simp only [blend, Nat.add_mul,Nat.mul_add,Nat.one_mul,
        Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_one]
    have test (i : I) :
        (y.den < factor xs*y.num i → x.den < factor xs*x.num i) ∧
        (x.den ≤ factor xs*x.num i → y.den ≤ factor xs*y.num i) := by
      have num : factor xs*(blend x y 1 k).num i =
          y.den*(factor xs*x.num i)+k*x.den*(factor xs*y.num i) := by
        simp only [blend,Nat.one_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
      apply scalar_test box.1 (box.2 i (complete i)) k big
      · rw [← den, ← num, ← threshold, ← threshold, above]
      · have eq := congrFun atLeast i
        simp only [full] at eq
        rw [← den, ← num]
        exact decide_eq_decide.mp eq
    constructor
    · intro i active
      exact (threshold _ _ _).mpr ((test i).1 ((threshold _ _ _).mp active))
    · intro i active
      exact decide_eq_true ((test i).2 (of_decide_eq_true active))
    · intro i active
      have yi := of_decide_eq_true active
      rw [raw]
      have positive := Nat.mul_pos (Nat.mul_pos (show 0 < k by omega) box.1) yi
      apply decide_eq_true
      change 0 < 1*y.den*x.num i + k*x.den*y.num i
      omega

/-- A single flag comparison near the second endpoint certifies
    affordability and the original flag at every rational point
    short of that endpoint. Both endpoints must be affordable. -/
theorem probe_iff (complete : ∀ i, i ∈ xs)
    (hx : Region xs rows p q x) (hy : Region xs rows p q y) :
    SameFlag xs x (blend x y 1 (nearWeight xs y)) ↔
      ∀ a c, 0 < a → Region xs rows p q (blend x y a c) ∧
        SameFlag xs x (blend x y a c) := by
  constructor
  · intro sample a c pos
    have bd := (boundary_test complete hx.1 hy.1.1).mpr sample
    obtain ⟨f,g,h⟩ := boundary_supports bd pos hy.1.1 c
    exact ⟨boundary_region bd pos hx hy c,f.symm,g.symm,h.symm⟩
  · intro all
    exact (all 1 (nearWeight xs y) (by decide)).2

/-- A flag shared by two possibly different programs has one strict
    representative for both, even with independent row errors. -/
def Strict (xs : List I) (rows : List (Row I)) (p q : Nat) (x : Weights I) :=
  Box xs x ∧ p*x.den < q*total xs x.num ∧
    ∀ r ∈ rows, 2*r.E*total xs (charge xs x r) < r.cap*x.den

theorem strict_levels (sl : Slack p q) (safe : ∀ r ∈ rows, Safe r)
    (flag : Flag xs rows F G H) (room : reserve xs rows ≤ Z) :
    Strict xs rows p q (levels xs F G H Z) := by
  have large : 1 < Z := by unfold reserve at room; omega
  obtain ⟨box,lo⟩ := levels_capacity flag large sl
  exact ⟨box, lo, fun _ mem => levels_slack flag safe room mem⟩

theorem shared_levels {new : List (Row I)} {p' q' : Nat}
    (sl : Slack p q) (sl' : Slack p' q')
    (safe : ∀ r ∈ rows, Safe r) (safe' : ∀ r ∈ new, Safe r)
    (oldFlag : Flag xs rows F G H) (newFlag : Flag xs new F G H) :
    ∃ x, Strict xs rows p q x ∧ Strict xs new p' q' x ∧
      support (trim xs x) = F ∧ full xs x = G ∧ support x = H := by
  have large : 1 < reserve xs rows + reserve xs new := by unfold reserve; omega
  exact ⟨_,strict_levels sl safe oldFlag (Nat.le_add_right _ _),
    strict_levels sl' safe' newFlag (Nat.le_add_left _ _),levels_support oldFlag large⟩

/-- The open band is sharp for strict acceptance of b ticks and
    exclusion of b+1 ticks. A particular row need not realize both. -/
theorem sharp_error (r : Row I) :
    gap r.cap ((2*r.b+1)*r.E) < r.E ↔
    (∀ k, k ≤ r.b → 2*r.E*k < r.cap) ∧
    (∀ k, r.b < k → r.cap < 2*r.E*k) := by
  rw [← error_iff]
  constructor
  · intro safe
    refine ⟨fun k h => (integral_test safe k).2.mpr h, ?_⟩
    intro k h
    have := (integral_test safe k).1
    omega
  · rintro ⟨yes,no⟩
    exact ⟨yes _ (Nat.le_refl _),no _ (Nat.lt_succ_self _)⟩

/-! A direct formulation for caps not derived by shifting a cutoff.
    Extraction and realization work even at a tie. Only invariance
    under perturbations needs a margin. -/

def ActualFace (xs : List I) (rows : List (Row I)) (s : I → Bool) :=
  (∃ i ∈ xs, s i = true) ∧
    ∀ r ∈ rows, 2*r.E*total xs (marked r s) ≤ r.cap

theorem actual_supports (sl : Slack p q) :
    (∃ x, Region xs rows p q x ∧ support (trim xs x) = s) ↔
      ActualFace xs rows s := by
  constructor
  · rintro ⟨x,ok,rfl⟩
    refine ⟨nonempty_support (normalized sl ok.1.1 ok.2.1),?_⟩
    intro r hr
    have h := total_le (xs := xs) (fun i _ => (charge_bounds xs x r i).1)
    rw [total_mul] at h
    apply Nat.le_of_mul_le_mul_left _ ok.1.1
    rw [Nat.mul_left_comm x.den, Nat.mul_comm x.den r.cap]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (ok.2.2 r hr)
  · rintro ⟨active,caps⟩
    obtain ⟨normal,_,_⟩ := uniform_data active
    refine ⟨uniform xs s,⟨simplex_box normal,?_,?_⟩,(uniform_trim active).1⟩
    · unfold Enough
      rw [normal.2]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt sl.2)
    · intro r hr
      have eq : charge xs (uniform xs s) r = fun i =>
          (uniform xs s).den * marked r s i := funext (canonical_activation active r)
      unfold Paid
      rw [eq,total_mul,Nat.mul_left_comm, Nat.mul_comm r.cap]
      exact Nat.mul_le_mul_left _ (caps r hr)

/-- Matched limits are expressed in each row's own numerator units.
    A rejected support needs only one separating meter. -/
structure Margins (xs : List I) (rows : List (Row I))
    (accept : (I → Bool) → Prop) (err : Row I → Nat) : Prop where
  pass : ∀ s, accept s → ∀ r ∈ rows,
    2*r.E*total xs (marked r s) + err r < r.cap
  fail : ∀ s, ¬ accept s → ∃ r ∈ rows,
    r.cap + err r < 2*r.E*total xs (marked r s)

def changeCap (r : Row I) (limit : Nat) := { r with cap := limit }

theorem perturbed_supports {accept : (I → Bool) → Prop} {err : Row I → Nat}
    (sl : Slack p q) (margin : Margins xs rows accept err) (limit : Row I → Nat)
    (drift : ∀ r ∈ rows, gap (limit r) r.cap ≤ err r) :
    (∃ x, Region xs (rows.map fun r => changeCap r (limit r)) p q x ∧
      support (trim xs x) = s) ↔ (∃ i ∈ xs, s i = true) ∧ accept s := by
  rw [actual_supports sl]
  constructor
  · rintro ⟨active,ok⟩
    refine ⟨active,Classical.byContradiction ?_⟩
    intro bad
    obtain ⟨r,hr,fail⟩ := margin.fail s bad
    have e := drift r hr
    unfold gap at e
    have h := ok _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
    change 2*r.E*total xs (marked r s) ≤ limit r at h
    omega
  · rintro ⟨active,yes⟩
    refine ⟨active,?_⟩
    intro v mv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mv
    have h := margin.pass s yes r hr
    have e := drift r hr
    unfold gap at e
    change 2*r.E*total xs (marked r s) ≤ limit r
    omega

end StableRows
