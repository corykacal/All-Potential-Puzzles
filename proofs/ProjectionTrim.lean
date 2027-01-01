import Init

/-!
Finite accounting for the three-dimensional projection surface.
Values are natural numerators with a positive common denominator q.
The list of stage identifiers enumerates the stages once, and a group is
a Boolean predicate. Each group bound b/e uses its own rational units.

The input inequalities for X and Y come from ordered samples along the
surface. The geometry supplying those inequalities, continuity and the
homotopy of real path spaces are outside this finite argument.
-/

namespace ProjectionTrim

variable {I : Type} {xs : List I} {q b e a c : Nat} {g : I → Bool}

def total (xs : List I) (f : I → Nat) : Nat :=
  match xs with
  | [] => 0
  | i :: rest => f i + total rest f

theorem total_add (xs : List I) (f h : I → Nat) :
    total xs (fun i => f i + h i) = total xs f + total xs h := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [total, ih]; omega

theorem total_mul (xs : List I) (k : Nat) (f : I → Nat) :
    total xs (fun i => k * f i) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => simp only [total, ih, Nat.mul_add]

theorem total_const (xs : List I) (k : Nat) :
    total xs (fun _ => k) = xs.length * k := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => simp only [total, ih, List.length_cons, Nat.succ_mul]; omega

theorem total_le {f h : I → Nat} (ok : ∀ i ∈ xs, f i ≤ h i) :
    total xs f ≤ total xs h := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    exact Nat.add_le_add (ok i (by simp)) (ih (fun j hj => ok j (by simp [hj])))

theorem saturated {f h : I → Nat} (lower : ∀ i ∈ xs, f i ≤ h i)
    (upper : total xs h ≤ total xs f) : ∀ i ∈ xs, h i = f i := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have first := lower i (by simp)
    have rest : ∀ j ∈ xs, f j ≤ h j := fun j hj => lower j (by simp [hj])
    have hr := total_le rest
    simp only [total] at upper
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · omega
    · exact ih rest (by omega) j hmem

def gap (x y : Nat) := x-y + (y-x)

/-- The intermediate sample m can be taken anywhere between u and v. -/
structure Reading (I : Type) where
  u : I → Nat
  v : I → Nat
  m : I → Nat
  X : I → Nat
  Y : I → Nat

def Local (t : Reading I) (gross : Nat) (i : I) :=
  gross ≤ t.X i + 2 * (t.u i + t.v i) ∧
  t.u i + gap (t.u i) (t.m i) + gap (t.m i) (t.v i) + t.v i ≤ t.Y i

def Tight (t : Reading I) (gross : Nat) (i : I) :=
  t.u i = t.m i ∧ t.m i = t.v i ∧
  t.X i + 4 * t.u i = gross ∧ t.Y i = 2 * t.u i

/-- Here gross = (D + 4) q. Both caps saturate and the settings sum to q. -/
theorem force_settings (t : Reading I) (gross : Nat)
    (localBound : ∀ i ∈ xs, Local t gross i)
    (capX : total xs t.X + 4*q ≤ xs.length * gross)
    (capY : total xs t.Y ≤ 2*q) :
    (∀ i ∈ xs, Tight t gross i) ∧ total xs t.u = q ∧
    total xs t.X + 4*q = xs.length * gross ∧ total xs t.Y = 2*q := by
  have low : ∀ i ∈ xs, gross ≤ t.X i + 2*t.Y i := by
    intro i hi
    have h := localBound i hi
    unfold Local at h
    omega
  have floor := total_le low
  rw [total_const, total_add, total_mul] at floor
  have exactStage : ∀ i ∈ xs, Tight t gross i := by
    have pinned := saturated low (by rw [total_const, total_add, total_mul]; omega)
    intro i hi
    have hp := pinned i hi
    have h := localBound i hi
    unfold Local gap at h
    unfold Tight
    omega
  have hu : total xs t.Y = total xs (fun i => 2 * t.u i) := by
    exact Nat.le_antisymm
      (total_le (fun i hi => Nat.le_of_eq (exactStage i hi).2.2.2))
      (total_le (fun i hi => Nat.le_of_eq (exactStage i hi).2.2.2.symm))
  rw [total_mul] at hu
  exact ⟨exactStage, by omega, by omega, by omega⟩

private theorem scale_diff (s t k : Nat) : (s-t)*k = s*k - t*k := by
  rcases Nat.le_total s t with h | h
  · have h' := Nat.mul_le_mul_right k h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_mul, Nat.sub_eq_zero_of_le h']
  · have h' := congrArg (fun n => n*k) (Nat.sub_add_cancel h)
    simp only [Nat.add_mul] at h'
    omega

/-- Projection variation in a slot of slope s with scaled peak k.
The rising and falling pieces have length k in the height coordinate. -/
def slot (s t q k : Nat) :=
  gap (s*k + k) (t*k) +
  gap (s*(2*(q-k))) (t*(2*(q-k))) +
  gap (s*k) (t*k + k)

theorem slot_price (s t : Nat) {k : Nat} (hk : k ≤ q) :
    slot s t q k = if s = t then 2*k else 2*q*gap s t := by
  by_cases same : s = t
  · subst t
    simp only [slot, gap, if_true]
    omega
  rw [if_neg same]
  have hq : 2*q = 2*(q-k) + (k+k) := by omega
  rw [hq, Nat.add_mul, Nat.add_mul, Nat.mul_comm (2*(q-k)), Nat.mul_comm k]
  unfold slot gap
  simp only [Nat.add_mul, scale_diff]
  rcases Nat.lt_or_ge s t with lt | ge
  · have h := Nat.mul_le_mul_right k lt
    rw [Nat.succ_mul] at h
    have h2 := Nat.mul_le_mul_right (2*(q-k)) (Nat.le_of_lt lt)
    omega
  · have h := Nat.mul_le_mul_right k (show t+1 ≤ s by omega)
    rw [Nat.succ_mul] at h
    have h2 := Nat.mul_le_mul_right (2*(q-k)) ge
    omega

structure Weights (I : Type) where
  num : I → Nat
  den : Nat

def Simplex (xs : List I) (x : Weights I) :=
  0 < x.den ∧ total xs x.num = x.den

def bump (xs : List I) (x : Weights I) (g : I → Bool) (i : I) :=
  if g i then min x.den ((xs.length + 1)*x.num i) else 0

def Paid (xs : List I) (x : Weights I) (g : I → Bool) (b e : Nat) :=
  e * total xs (bump xs x g) ≤ x.den * b

def marked (x : Weights I) (g : I → Bool) (i : I) : Nat :=
  if g i then (if 0 < x.num i then 1 else 0) else 0

def Allowed (xs : List I) (x : Weights I) (g : I → Bool) (b e : Nat) :=
  e * total xs (marked x g) ≤ b

variable {x : Weights I}

/-- One slot group. The common fixed term B includes the vertical
and off-slope costs. For x in the simplex the total price has no
other variable term than twice the sum of active peaks. -/
theorem meter_formula (hx : Simplex xs x) (B : Nat) (price : I → Nat)
    (law : ∀ i ∈ xs, price i + 4*x.num i = (4+B)*x.den + 2*bump xs x g i) :
    total xs price + 4*x.den =
      xs.length * ((4+B)*x.den) + 2 * total xs (bump xs x g) := by
  have h : total xs (fun i => price i + 4*x.num i) =
      total xs (fun i => (4+B)*x.den + 2*bump xs x g i) := by
    exact Nat.le_antisymm (total_le (fun i hi => Nat.le_of_eq (law i hi)))
      (total_le (fun i hi => Nat.le_of_eq (law i hi).symm))
  rw [total_add, total_mul, hx.2, total_add, total_const, total_mul] at h
  exact h

/-- The common denominator need not be divisible by the number of
stages plus one. Natural subtraction implements the positive part. -/
def excess (xs : List I) (x : Weights I) (i : I) :=
  (xs.length + 1)*x.num i - x.den

def trim (xs : List I) (x : Weights I) : Weights I :=
  ⟨excess xs x, total xs (excess xs x)⟩

theorem retained_mass (hx : Simplex xs x) : x.den ≤ (trim xs x).den := by
  have h : total xs (fun i => (xs.length + 1)*x.num i) ≤
      total xs (fun i => excess xs x i + x.den) :=
    total_le (fun i _ => by unfold excess; omega)
  rw [total_mul, hx.2, Nat.succ_mul, total_add, total_const] at h
  change x.den ≤ total xs (excess xs x)
  omega

theorem trim_normal (hx : Simplex xs x) : Simplex xs (trim xs x) :=
  ⟨Nat.lt_of_lt_of_le hx.1 (retained_mass hx), rfl⟩

theorem support_cost (xs : List I) (x : Weights I) (g : I → Bool) :
    x.den * total xs (marked (trim xs x) g) ≤ total xs (bump xs x g) := by
  rw [← total_mul]
  apply total_le
  intro i _
  simp only [marked, trim, excess, bump]
  cases g i <;> simp
  split <;> simp_all <;> omega

theorem extract_face (hx : Simplex xs x) (paid : Paid xs x g b e) :
    Allowed xs (trim xs x) g b e := by
  apply Nat.le_of_mul_le_mul_left _ hx.1
  rw [Nat.mul_left_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (support_cost xs x g)) paid

theorem face_paid (allowed : Allowed xs x g b e) : Paid xs x g b e := by
  have h : total xs (bump xs x g) ≤ x.den * total xs (marked x g) := by
    rw [← total_mul]
    apply total_le
    intro i _
    simp only [bump, marked]
    cases g i <;> simp
    by_cases h : 0 < x.num i
    · simp [h]; exact Nat.min_le_left _ _
    · simp [Nat.eq_zero_of_not_pos h]
  unfold Paid
  refine Nat.le_trans (Nat.mul_le_mul_left e h) ?_
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ allowed

/-- Straight segment from x to its normalized trim at t = c/(a+c). -/
def segment (xs : List I) (x : Weights I) (a c : Nat) : Weights I :=
  let y := trim xs x
  ⟨fun i => a*y.den*x.num i + c*x.den*y.num i, (a+c)*y.den*x.den⟩

def Same (x y : Weights I) := ∀ i, x.num i*y.den = y.num i*x.den

theorem segment_start (xs : List I) (x : Weights I) :
    Same (segment xs x 1 0) x := by
  intro i
  simp [segment, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem segment_finish (xs : List I) (x : Weights I) :
    Same (segment xs x 0 1) (trim xs x) := by
  intro i
  simp [segment, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem segment_normal (hx : Simplex xs x) (h : 0 < a+c) :
    Simplex xs (segment xs x a c) := by
  have hy := trim_normal hx
  refine ⟨Nat.mul_pos (Nat.mul_pos h hy.1) hx.1, ?_⟩
  simp only [segment, total_add, total_mul, hx.2, hy.2]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem segment_support (xs : List I) (x : Weights I) (a c : Nat) (i : I)
    (h : 0 < (segment xs x a c).num i) : 0 < x.num i := by
  by_cases h0 : x.num i = 0
  · simp [segment, trim, excess, h0] at h
  · omega

theorem segment_face (allowed : Allowed xs x g b e) (a c : Nat) :
    Allowed xs (segment xs x a c) g b e := by
  unfold Allowed at *
  refine Nat.le_trans (Nat.mul_le_mul_left e (total_le ?_)) allowed
  intro i _
  simp only [marked]
  by_cases h : 0 < (segment xs x a c).num i
  · simp [h, segment_support xs x a c i h]
  · cases g i <;> simp [h]

theorem segment_bump (xs : List I) (x : Weights I) (g : I → Bool) (a c : Nat) (i : I) :
    bump xs (segment xs x a c) g i ≤ (a+c)*(trim xs x).den * bump xs x g i := by
  simp only [bump]
  cases g i with
  | false => simp
  | true =>
    simp only [if_true]
    rcases Nat.le_total x.den ((xs.length+1)*x.num i) with h | h
    · rw [Nat.min_eq_left h]
      exact Nat.min_le_left _ _
    · rw [Nat.min_eq_right h]
      have zero : (trim xs x).num i = 0 := Nat.sub_eq_zero_of_le h
      refine Nat.le_trans (Nat.min_le_right _ _) ?_
      simp only [segment, zero, Nat.mul_zero, Nat.add_zero]
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right a c))

theorem segment_paid (paid : Paid xs x g b e) (a c : Nat) :
    Paid xs (segment xs x a c) g b e := by
  have h := total_le (xs := xs) (f := bump xs (segment xs x a c) g)
    (h := fun i => (a+c)*(trim xs x).den * bump xs x g i)
    (fun i _ => segment_bump xs x g a c i)
  rw [total_mul] at h
  unfold Paid
  refine Nat.le_trans (Nat.mul_le_mul_left e h) ?_
  rw [Nat.mul_left_comm]
  simp only [segment, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ paid)

/-- For the meter of slope t, ls lists the other slopes. The target
slot height comes from the settings. Heights at other slopes may vary. -/
def fixedPart (t : Nat) (ls : List Nat) :=
  3*t + 2*total ls (fun s => gap s t)

def projection (xs : List I) (x : Weights I) (g : I → Bool)
    (t : Nat) (ls : List Nat) (peaks : I → Nat → Nat) (i : I) :=
  4*(x.den - x.num i) + 3*t*x.den +
    slot t t x.den (bump xs x g i) +
    total ls (fun s => slot s t x.den (peaks i s))

private theorem member_cost (xs : List I) (f : I → Nat) (i : I) (hi : i ∈ xs) :
    f i ≤ total xs f := by
  induction xs with
  | nil => simp at hi
  | cons j ys ih =>
    rw [total]
    rcases List.mem_cons.mp hi with rfl | hm
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

theorem projection_law (hx : Simplex xs x) (g : I → Bool)
    (t : Nat) (ls : List Nat) (off : t ∉ ls) (peaks : I → Nat → Nat)
    (bounded : ∀ i ∈ xs, ∀ s ∈ ls, peaks i s ≤ x.den) :
    ∀ i ∈ xs, projection xs x g t ls peaks i + 4*x.num i =
      (4 + fixedPart t ls)*x.den + 2*bump xs x g i := by
  intro i hi
  have within := member_cost xs x.num i hi
  rw [hx.2] at within
  have peak : bump xs x g i ≤ x.den := by
    unfold bump
    split
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  have heq : ∀ s ∈ ls, slot s t x.den (peaks i s) = 2*x.den*gap s t := by
    intro s hs
    rw [slot_price s t (bounded i hi s hs), if_neg (show s ≠ t from fun e => off (e ▸ hs))]
  have rest : total ls (fun s => slot s t x.den (peaks i s)) =
      total ls (fun s => 2*x.den*gap s t) :=
    Nat.le_antisymm (total_le (fun s hs => Nat.le_of_eq (heq s hs)))
      (total_le (fun s hs => Nat.le_of_eq (heq s hs).symm))
  rw [projection, rest, slot_price t t peak, if_pos rfl, total_mul, fixedPart,
    Nat.add_mul, Nat.add_mul]
  rw [Nat.mul_assoc 2 x.den, Nat.mul_comm x.den (total ls (fun s => gap s t)),
    ← Nat.mul_assoc 2]
  omega

/-- Add four units back on both sides to avoid signed caps.
The budget is C + 2*b/e in physical units, where C = n*(4+B)-4. -/
theorem projection_iff (hx : Simplex xs x) (g : I → Bool) (b e : Nat)
    (t : Nat) (ls : List Nat) (off : t ∉ ls) (peaks : I → Nat → Nat)
    (bounded : ∀ i ∈ xs, ∀ s ∈ ls, peaks i s ≤ x.den) :
    e*(total xs (projection xs x g t ls peaks) + 4*x.den) ≤
      e*(xs.length * ((4 + fixedPart t ls)*x.den)) + 2*(x.den*b) ↔
      Paid xs x g b e := by
  have law := projection_law hx g t ls off peaks bounded
  rw [meter_formula hx _ _ law, Nat.mul_add, Nat.mul_left_comm e 2]
  unfold Paid
  omega

/-- A simultaneous test list and a support independent of the bounds. -/
structure Test (I : Type) where
  group : I → Bool
  b : Nat
  e : Nat
  positive : 0 < e

def Region (xs : List I) (tests : List (Test I)) (x : Weights I) :=
  Simplex xs x ∧ ∀ t ∈ tests, Paid xs x t.group t.b t.e

def support (x : Weights I) (i : I) := decide (0 < x.num i)

def indicator (s : I → Bool) (i : I) : Nat := if s i then 1 else 0

def uniform (xs : List I) (s : I → Bool) : Weights I :=
  ⟨indicator s, total xs (indicator s)⟩

def Face (xs : List I) (tests : List (Test I)) (s : I → Bool) :=
  (∃ i ∈ xs, s i = true) ∧ ∀ t ∈ tests, Allowed xs (uniform xs s) t.group t.b t.e

variable {tests : List (Test I)}

theorem nonempty_support (hx : Simplex xs x) : ∃ i ∈ xs, support x i = true := by
  have pos := hx.1
  rw [← hx.2] at pos
  clear hx
  induction xs with
  | nil => simp [total] at pos
  | cons i xs ih =>
    rw [total] at pos
    by_cases h : 0 < x.num i
    · exact ⟨i, by simp, by simp [support, h]⟩
    obtain ⟨j, hj, yes⟩ := ih (by omega)
    exact ⟨j, List.mem_cons_of_mem _ hj, yes⟩

theorem region_face (ok : Region xs tests x) : Face xs tests (support (trim xs x)) := by
  refine ⟨nonempty_support (trim_normal ok.1), ?_⟩
  intro t ht
  have allowed := extract_face ok.1 (ok.2 t ht)
  have eq : marked (uniform xs (support (trim xs x))) t.group = marked (trim xs x) t.group := by
    funext i
    by_cases h : 0 < (trim xs x).num i <;> simp [marked, uniform, indicator, support, h]
  unfold Allowed at *
  rw [eq]
  exact allowed

theorem uniform_realization {s : I → Bool} (ok : Face xs tests s) :
    Region xs tests (uniform xs s) ∧ support (uniform xs s) = s := by
  obtain ⟨i, hi, yes⟩ := ok.1
  have bound := member_cost xs (indicator s) i hi
  have pos : 0 < total xs (indicator s) :=
    Nat.lt_of_lt_of_le (by simp [indicator, yes]) bound
  refine ⟨⟨⟨pos, rfl⟩, fun t ht => face_paid (ok.2 t ht)⟩, ?_⟩
  funext j
  cases h : s j <;> simp [support, uniform, indicator, h]

theorem region_segment (ok : Region xs tests x) (h : 0 < a+c) :
    Region xs tests (segment xs x a c) :=
  ⟨segment_normal ok.1 h, fun t ht => segment_paid (ok.2 t ht) a c⟩

theorem region_iff (xs : List I) (tests : List (Test I)) :
    (∃ x, Region xs tests x) ↔ (∃ s, Face xs tests s) := by
  constructor
  · rintro ⟨x, ok⟩
    exact ⟨_, region_face ok⟩
  · rintro ⟨s, ok⟩
    exact ⟨_, (uniform_realization ok).1⟩

/-- Discrete witness for the first two caps in the reverse direction. -/
def canonical (x : Weights I) (gross : Nat) : Reading I :=
  ⟨x.num, x.num, x.num, fun i => gross - 4*x.num i, fun i => 2*x.num i⟩

theorem canonical_caps (hx : Simplex xs x) {gross : Nat} (enough : 4*x.den ≤ gross) :
    (∀ i ∈ xs, Local (canonical x gross) gross i ∧ Tight (canonical x gross) gross i) ∧
    total xs (canonical x gross).X + 4*x.den = xs.length * gross ∧
    total xs (canonical x gross).Y = 2*x.den := by
  have h : ∀ i ∈ xs, Local (canonical x gross) gross i ∧ Tight (canonical x gross) gross i := by
    intro i hi
    have limit := member_cost xs x.num i hi
    rw [hx.2] at limit
    simp only [Local, Tight, canonical, gap]
    exact ⟨⟨by omega, by omega⟩, trivial, trivial, by omega, trivial⟩
  refine ⟨h, ?_, ?_⟩
  · have he : total xs (fun i => (canonical x gross).X i + 4*x.num i) =
        total xs (fun _ => gross) :=
      Nat.le_antisymm (total_le (fun i hi => Nat.le_of_eq (h i hi).2.2.2.1))
        (total_le (fun i hi => Nat.le_of_eq (h i hi).2.2.2.1.symm))
    rw [total_add, total_mul, hx.2, total_const] at he
    exact he
  · simp only [canonical, total_mul, hx.2]

end ProjectionTrim
