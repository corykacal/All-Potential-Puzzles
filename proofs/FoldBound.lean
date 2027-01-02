prelude
import Init

/-!
Arithmetic of the swapped blocks in research/gates/two_passages.md.

Clear denominators for the finite trajectories and reference orbit being
compared. Vectors have nonnegative integer coordinates. All bills and
the unit d use the same scale. The list J enumerates slider coordinates.
A half starts at reset and includes visits numbered 0 through r.
Two halves are read inwards, with a shared last visit for odd length
and with one extra switch across the middle for even length.

No uniqueness or symmetry of a competitor is required. The central
inequality also applies to two different poses. The hypotheses on the
admissible set are local and only needed up to the chosen depth r.
-/

namespace FoldBound

variable {I : Type}

abbrev Vec (I : Type) := I → Nat

structure Pose (I : Type) where
  x : Vec I
  p : Vec I

def below (x y : Vec I) := ∀ i, x i ≤ y i

def mass : List I → Vec I → Int
  | [], _ => 0
  | i::J, x => (x i : Int) + mass J x

def excess : List I → Vec I → Vec I → Int
  | [], _, _ => 0
  | i::J, x, y => ((x i - y i : Nat) : Int) + excess J x y

def dist (J : List I) (x y : Vec I) : Int := excess J x y + excess J y x

theorem nonneg (J : List I) (x y : Vec I) : 0 ≤ excess J x y := by
  induction J with
  | nil => exact Int.le_refl _
  | cons i J ih =>
    simp only [excess] at *
    omega

theorem vanishes (J : List I) {x y : Vec I} (le : below x y) : excess J x y = 0 := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    simp only [excess] at *
    have := le i
    omega

theorem triangle (J : List I) (x y z : Vec I) :
    excess J x z ≤ excess J x y + excess J y z := by
  induction J with
  | nil => exact Int.le_refl _
  | cons i J ih =>
    simp only [excess] at *
    omega

theorem balance (J : List I) (x y : Vec I) :
    mass J x - mass J y = excess J x y - excess J y x := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    simp only [mass, excess] at *
    omega

theorem mass_bound (J : List I) (x y : Vec I) :
    mass J x ≤ mass J y + excess J x y := by
  have := balance J x y
  have := nonneg J y x
  omega

/-- Application to a monotone nonexpansive cap G. Take u = U_i,
    v = G(max(x,u)), w = G(u) and p ≤ G(x) ≤ v. Only this finite
    comparison is needed, even if G does not preserve any fixed mesh. -/
theorem one_step (J : List I) {x p u v w : Vec I}
    (cap : below p v) (lipschitz : dist J v w ≤ dist J (fun i => max (x i) (u i)) u) :
    excess J p w ≤ excess J x u := by
  have identity : dist J (fun i => max (x i) (u i)) u = excess J x u := by
    unfold dist
    rw [vanishes J (fun i => Nat.le_max_right (x i) (u i)), Int.add_zero]
    clear lipschitz
    induction J with
    | nil => rfl
    | cons i J ih =>
      simp only [excess] at *
      omega
  have upper := triangle J p v w
  rw [vanishes J cap] at upper
  rw [identity] at lipschitz
  unfold dist at lipschitz
  have := nonneg J w v
  omega

def discount (J : List I) (a : Pose I) := mass J a.x + mass J a.p

def change (J : List I) (a b : Pose I) := dist J a.x b.p + dist J a.p b.x

theorem switch (J : List I) (a b : Pose I) :
    change J a b = discount J a - discount J b +
      2 * excess J b.x a.p + 2 * excess J b.p a.x := by
  unfold change dist discount
  have e := balance J a.x b.p
  have f := balance J a.p b.x
  omega

def total : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => total n f + f n

def half (J : List I) (C : Int) (z : Nat → Pose I) (r : Nat) :=
  C - discount J (z 0) + total r (fun i => change J (z i) (z (i+1)))

def errors (J : List I) (z : Nat → Pose I) (r : Nat) :=
  total r (fun i => excess J (z (i+1)).x (z i).p)

def other (J : List I) (z : Nat → Pose I) (r : Nat) :=
  total r (fun i => excess J (z (i+1)).p (z i).x)

theorem telescope (J : List I) (C : Int) (z : Nat → Pose I) (r : Nat) :
    half J C z r = C - discount J (z r) + 2*errors J z r + 2*other J z r := by
  induction r with
  | zero => simp [half, errors, other, total]
  | succ n ih =>
    simp only [half, errors, other, total] at *
    rw [switch]
    omega

variable {J : List I} {U : Nat → Vec I} {z y : Nat → Pose I} {r : Nat}

/-- Only the first input needs the box bound. The second condition
    is the local, one-sided nonexpansion proved above by one_step. -/
structure Controlled (J : List I) (U : Nat → Vec I) (z : Nat → Pose I) (r : Nat) : Prop where
  start : below (z 0).x (U 0)
  each : ∀ i, i ≤ r → excess J (z i).p (U (i+1)) ≤ excess J (z i).x (U i)

theorem propagate (ok : Controlled J U z r) :
    excess J (z r).x (U r) ≤ errors J z r := by
  induction r with
  | zero => rw [vanishes J ok.start]; exact Int.le_refl _
  | succ n ih =>
    have old := ih ⟨ok.start, fun i hi => ok.each i (by omega)⟩
    have h := ok.each n (by omega)
    have e := triangle J (z (n+1)).x (z n).p (U (n+1))
    simp only [errors, total] at old ⊢
    omega

theorem error_bounds (ok : Controlled J U z r) :
    mass J (z r).x ≤ mass J (U r) + errors J z r ∧
    mass J (z r).p ≤ mass J (U (r+1)) + errors J z r := by
  have x := propagate ok
  have p := ok.each r (Nat.le_refl _)
  have a := mass_bound J (z r).x (U r)
  have b := mass_bound J (z r).p (U (r+1))
  omega

theorem other_nonneg (J : List I) (z : Nat → Pose I) (r : Nat) : 0 ≤ other J z r := by
  induction r with
  | zero => exact Int.le_refl _
  | succ n ih =>
    simp only [other, total] at *
    exact Int.add_nonneg ih (nonneg J _ _)

def orbit (U : Nat → Vec I) (i : Nat) : Pose I := ⟨U i, U (i+1)⟩
def Descends (U : Nat → Vec I) (r : Nat) := ∀ i, i ≤ r → below (U (i+1)) (U i)

theorem half_bound (C : Int) (ok : Controlled J U z r) :
    C - discount J (orbit U r) ≤ half J C z r := by
  obtain ⟨a,b⟩ := error_bounds ok
  have h := other_nonneg J z r
  rw [telescope]
  simp only [orbit, discount]
  omega

/-- The center estimate uses no symmetrization, even in a nonconvex set. -/
theorem center (J : List I) (a b : Pose I) :
    discount J a + discount J b ≤ change J a b + 2*mass J a.p + 2*mass J b.p := by
  have h := balance J a.x b.p
  have g := balance J b.x a.p
  have l := nonneg J b.p a.x
  have k := nonneg J a.p b.x
  unfold discount change dist
  omega

def oddBill (J : List I) (C : Int) (z y : Nat → Pose I) (r : Nat) :=
  half J C z r + half J C y r

def evenBill (J : List I) (C : Int) (z y : Nat → Pose I) (r : Nat) :=
  oddBill J C z y r + change J (z r) (y r)

theorem odd_bound (C : Int) (left : Controlled J U z r) (right : Controlled J U y r) :
    2*(C - discount J (orbit U r)) ≤ oddBill J C z y r := by
  have a := half_bound C left
  have b := half_bound C right
  unfold oddBill
  omega

theorem even_bound (C : Int) (left : Controlled J U z r) (right : Controlled J U y r) :
    2*(C - 2*mass J (U (r+1))) ≤ evenBill J C z y r := by
  have a := (error_bounds left).2
  have b := (error_bounds right).2
  have c := center J (z r) (y r)
  have l := other_nonneg J z r
  have k := other_nonneg J y r
  unfold evenBill oddBill
  rw [telescope, telescope]
  omega

theorem orbit_half (J : List I) (C : Int) (down : Descends U r) :
    half J C (orbit U) r = C - discount J (orbit U r) := by
  induction r with
  | zero => simp [half, total]
  | succ n ih =>
    have prev := ih (fun i hi => down i (by omega))
    have step := switch J (orbit U n) (orbit U (n+1))
    have le : below (U (n+1+1)) (U n) := fun i =>
      Nat.le_trans (down (n+1) (by omega) i) (down n (by omega) i)
    have eq : below (U (n+1)) (U (n+1)) := fun _ => Nat.le_refl _
    simp only [orbit] at step
    rw [vanishes J eq, vanishes J le] at step
    simp only [half, total, orbit] at prev ⊢
    omega

theorem orbit_odd (J : List I) (C : Int) (down : Descends U r) :
    oddBill J C (orbit U) (orbit U) r = 2*(C - discount J (orbit U r)) := by
  unfold oddBill
  rw [orbit_half J C down]
  omega

theorem orbit_even (J : List I) (C : Int) (down : Descends U r) :
    evenBill J C (orbit U) (orbit U) r = 2*(C - 2*mass J (U (r+1))) := by
  unfold evenBill
  rw [orbit_odd J C down]
  have eq := balance J (U r) (U (r+1))
  simp only [orbit, discount, change, dist]
  rw [vanishes J (down r (Nat.le_refl _))] at eq ⊢
  omega

/-! Independent last slider. false = A in [1,2], true = B in [3,4]. -/

def slot (b : Bool) : Nat → Bool
  | 0 => b
  | n+1 => !(slot b n)

def gate (d : Int) (b : Bool) (x : Int) :=
  if b then 3*d ≤ x ∧ x ≤ 4*d else d ≤ x ∧ x ≤ 2*d

def TagOK (d : Int) (b : Bool) (t : Nat → Int) (r : Nat) :=
  ∀ i, i ≤ r → gate d (slot b i) (t i)

def hop (x y : Int) : Int := (x-y).natAbs

def tagHalf (t : Nat → Int) : Nat → Int
  | 0 => t 0
  | n+1 => tagHalf t n + hop (t n) (t (n+1))

def Z (d : Int) (b : Bool) (r : Nat) :=
  if b then (r : Int)*d + 3*d else if r = 0 then d else (r : Int)*d + 2*d

def nearest (d : Int) (b : Bool) (r : Nat) (i : Nat) :=
  if slot b i then 3*d else if r = 0 then d else 2*d

variable {d : Int} {b : Bool} {t u : Nat → Int}

theorem tag_feasible (hd : 0 ≤ d) (b : Bool) (r : Nat) :
    TagOK d b (nearest d b r) r := by
  intro i _
  unfold gate nearest
  by_cases h : slot b i = true <;> by_cases k : r = 0 <;> simp [h,k] <;> omega

theorem tag_step (ok : TagOK d b t (r+1)) : d ≤ hop (t r) (t (r+1)) := by
  have a := ok r (by omega)
  have g := ok (r+1) (by omega)
  rw [slot] at g
  unfold hop
  cases h : slot b r <;> simp [h,gate] at a g <;> omega

theorem tag_bound (ok : TagOK d b t r) : Z d b r ≤ tagHalf t r := by
  induction r with
  | zero =>
    have a := ok 0 (by omega)
    cases b <;> simp [Z, tagHalf, gate, slot] at a ⊢ <;> omega
  | succ n ih =>
    have prev := ih (fun i hi => ok i (by omega))
    have step := tag_step ok
    rw [tagHalf]
    by_cases first : n = 0
    · subst n
      have g := ok 1 (by omega)
      cases b <;> simp [gate, slot, Z, tagHalf, hop] at prev step g ⊢ <;> omega
    · cases b <;> simp [Z, first, Int.ofNat_succ, Int.add_mul] at prev ⊢ <;> omega

theorem tag_attain (hd : 0 ≤ d) (b : Bool) (r : Nat) :
    tagHalf (nearest d b r) r = Z d b r := by
  induction r with
  | zero => cases b <;> simp [nearest, slot, tagHalf, Z]
  | succ n ih =>
    by_cases first : n = 0
    · subst n
      cases b <;> simp [tagHalf, nearest, slot, Z, hop] <;> omega
    · have eq : nearest d b (n+1) = nearest d b n := by
        funext i
        simp [nearest, first]
      rw [tagHalf, eq, ih]
      have step : hop (nearest d b n n) (nearest d b n (n+1)) = d := by
        by_cases h : slot b n = true <;> simp [nearest, slot, hop, h, first] <;> omega
      rw [step]
      cases b <;> simp [Z, first, Int.ofNat_succ, Int.add_mul] <;> omega

theorem opposite (b : Bool) (r : Nat) : slot (!b) r = !(slot b r) := by
  induction r with
  | zero => rfl
  | succ n ih => simp only [slot, ih]

def tagEven (t u : Nat → Int) (r : Nat) :=
  tagHalf t r + tagHalf u r + hop (t r) (u r)

def ZEven (d : Int) (r : Nat) := 2*((r : Int)*d) + 6*d

/-- The halves of an even list start at different labels. The two-visit
    case needs both endpoint prices and their central distance together. -/
theorem tag_even_bound (a : TagOK d b t r) (c : TagOK d (!b) u r) :
    ZEven d r ≤ tagEven t u r := by
  have bound1 := tag_bound a
  have bound2 := tag_bound c
  have x := a r (Nat.le_refl _)
  have y := c r (Nat.le_refl _)
  rw [opposite] at y
  by_cases first : r = 0
  · subst r
    cases b <;> simp [tagEven, tagHalf, ZEven, slot, gate, hop] at x y ⊢ <;> omega
  · have bridge : d ≤ hop (t r) (u r) := by
      unfold hop
      cases h : slot b r <;> simp [gate,h] at x y <;> omega
    unfold ZEven tagEven
    cases b <;> simp [Z,first] at bound1 bound2 <;> omega

theorem tag_even_attain (hd : 0 ≤ d) (b : Bool) (r : Nat) :
    tagEven (nearest d b r) (nearest d (!b) r) r = ZEven d r := by
  unfold tagEven ZEven
  rw [tag_attain hd, tag_attain hd]
  by_cases first : r = 0
  · subst r
    cases b <;> simp [hop, nearest, Z, slot] <;> omega
  · have bridge : hop (nearest d b r r) (nearest d (!b) r r) = d := by
      by_cases h : slot b r = true <;> simp [hop, nearest, opposite, h, first] <;> omega
    rw [bridge]
    cases b <;> simp [Z,first] <;> omega

/-! Complete prices. A can be restricted to the finitely many poses
    used by the competitor and the orbit when choosing a common scale.
    For G, the witness v is G(max(a.x,U_i)). Descents and membership
    follow from the initial invariant box and the recurrence U_{i+1}=G(U_i).
    The proofs require no contraction factor strictly below one. -/

def Allowed (A : Pose I → Prop) (z : Nat → Pose I) (r : Nat) :=
  ∀ i, i ≤ r → A (z i)

structure Local (J : List I) (U : Nat → Vec I) (A : Pose I → Prop) (r : Nat) : Prop where
  box : ∀ a, A a → below a.x (U 0)
  cap : ∀ a, A a → ∀ i, i ≤ r → ∃ v : Vec I, below a.p v ∧
    dist J v (U (i+1)) ≤ dist J (fun j => max (a.x j) (U i j)) (U i)
  down : Descends U r
  legal : Allowed A (orbit U) r

/-- The ordinary box with a cap given by G. -/
def inside (G : Vec I → Vec I) (u : Vec I) (a : Pose I) :=
  below a.x u ∧ below a.p (G a.x)

/-- It suffices to check the map against the finitely many reference
    rows, rather than against every pair of inputs. In scaled coordinates
    G can round its values down off the orbit. The orbit must be exact. -/
theorem from_map (G : Vec I → Vec I)
    (mono : ∀ x y, below x y → below (G x) (G y))
    (stable : below (G (U 0)) (U 0))
    (step : ∀ i, i ≤ r → G (U i) = U (i+1))
    (lipschitz : ∀ x, below x (U 0) → ∀ i, i ≤ r →
      dist J (G (fun j => max (x j) (U i j))) (G (U i)) ≤
        dist J (fun j => max (x j) (U i j)) (U i)) :
    Local J U (inside G (U 0)) r := by
  have down : Descends U r := by
    intro i hi
    induction i with
    | zero => rw [← step 0 hi]; exact stable
    | succ n ih =>
      have h := mono _ _ (ih (by omega))
      rw [step (n+1) hi, step n (by omega)] at h
      exact h
  refine ⟨fun _ h => h.1, ?_, down, ?_⟩
  · intro a ha i hi
    have h := lipschitz a.x ha.1 i hi
    rw [step i hi] at h
    refine ⟨G (fun j => max (a.x j) (U i j)), ?_, h⟩
    intro j
    exact Nat.le_trans (ha.2 j) (mono _ _ (fun k => Nat.le_max_left (a.x k) (U i k)) j)
  · intro i hi
    simp only [inside, orbit, step i hi]
    refine ⟨?_, fun _ => Nat.le_refl _⟩
    induction i with
    | zero => exact fun _ => Nat.le_refl _
    | succ n ih =>
      exact fun j => Nat.le_trans (down n (by omega) j) (ih (by omega) j)

variable {A : Pose I → Prop}

theorem control (law : Local J U A r) (ok : Allowed A z r) : Controlled J U z r := by
  refine ⟨law.box _ (ok 0 (by omega)), ?_⟩
  intro i hi
  obtain ⟨v,good,h⟩ := law.cap _ (ok i hi) i hi
  exact one_step J good h

def oddOK (A : Pose I → Prop) (d : Int) (b : Bool) (r : Nat)
    (z y : Nat → Pose I) (t u : Nat → Int) :=
  Allowed A z r ∧ Allowed A y r ∧ TagOK d b t r ∧ TagOK d b u r ∧
    z r = y r ∧ t r = u r

def evenOK (A : Pose I → Prop) (d : Int) (b : Bool) (r : Nat)
    (z y : Nat → Pose I) (t u : Nat → Int) :=
  Allowed A z r ∧ Allowed A y r ∧ TagOK d b t r ∧ TagOK d (!b) u r

def base (J : List I) (d : Int) := 6*(J.length : Int)*d
def rail (r : Nat) (d : Int) := (2*(r : Int)+3)*d

def oddCost (J : List I) (d : Int) (r : Nat) (z y : Nat → Pose I) (t u : Nat → Int) :=
  rail r d + oddBill J (base J d) z y r + tagHalf t r + tagHalf u r

def oddPrice (J : List I) (U : Nat → Vec I) (d : Int) (b : Bool) (r : Nat) :=
  rail r d + 2*(base J d - discount J (orbit U r) + Z d b r)

def evenCost (J : List I) (d : Int) (r : Nat) (z y : Nat → Pose I) (t u : Nat → Int) :=
  evenBill J (base J d) z y r + tagEven t u r

def evenPrice (J : List I) (U : Nat → Vec I) (d : Int) (r : Nat) :=
  2*(base J d - 2*mass J (U (r+1))) + ZEven d r

/-- For 2r+1 visits the orbit is legal and attains the rail-inclusive
    lower bound against every legal split at a shared center. -/
theorem odd_optimum (law : Local J U A r) (hd : 0 < d) (b : Bool) :
    oddOK A d b r (orbit U) (orbit U) (nearest d b r) (nearest d b r) ∧
    oddCost J d r (orbit U) (orbit U) (nearest d b r) (nearest d b r) =
      oddPrice J U d b r ∧
    ∀ z y t u, oddOK A d b r z y t u →
      oddPrice J U d b r ≤ oddCost J d r z y t u := by
  have pos : 0 ≤ d := by omega
  have tag := tag_feasible pos b r
  refine ⟨⟨law.legal, law.legal, tag, tag, rfl, rfl⟩, ?_, ?_⟩
  · unfold oddCost oddPrice
    rw [orbit_odd J _ law.down, tag_attain pos]
    omega
  · rintro z y t u ⟨az,ay,at',au,_,_⟩
    have h := odd_bound (base J d) (control law az) (control law ay)
    have a := tag_bound at'
    have g := tag_bound au
    unfold oddPrice oddCost
    omega

/-- For 2r+2 visits between resets, exclude the rail. The two central
    poses need not coincide. Their intervening switch is charged once. -/
theorem even_optimum (law : Local J U A r) (hd : 0 < d) (b : Bool) :
    evenOK A d b r (orbit U) (orbit U) (nearest d b r) (nearest d (!b) r) ∧
    evenCost J d r (orbit U) (orbit U) (nearest d b r) (nearest d (!b) r) =
      evenPrice J U d r ∧
    ∀ z y t u, evenOK A d b r z y t u →
      evenPrice J U d r ≤ evenCost J d r z y t u := by
  have pos : 0 ≤ d := by omega
  refine ⟨⟨law.legal, law.legal, tag_feasible pos _ _, tag_feasible pos _ _⟩, ?_, ?_⟩
  · unfold evenCost evenPrice
    rw [orbit_even J _ law.down, tag_even_attain pos]
  · rintro z y t u ⟨az,ay,at',au⟩
    exact Int.add_le_add (even_bound _ (control law az) (control law ay))
      (tag_even_bound at' au)


/-- Physical coordinates are 3d-x and 3d-p. These identities relate
    the two charges used in half to actual Manhattan distances. -/
def physical : List I → (I → Int) → (I → Int) → Int
  | [], _, _ => 0
  | i::J, x, y => hop (x i) (y i) + physical J x y

def reading (d : Int) (x : Vec I) (i : I) := 3*d - (x i : Int)

theorem physical_reset (J : List I) (a : Pose I) (d : Int)
    (x : ∀ i, (a.x i : Int) ≤ 3*d) (p : ∀ i, (a.p i : Int) ≤ 3*d) :
    physical J (fun _ => 0) (reading d a.x) + physical J (fun _ => 0) (reading d a.p) =
      base J d - discount J a := by
  induction J with
  | nil => simp [physical, base, discount, mass]
  | cons i J ih =>
    have l := x i
    have h := p i
    simp only [physical, hop, reading, base, discount, mass, List.length_cons, Int.ofNat_succ,
      Int.mul_add, Int.add_mul, Int.mul_one] at ih ⊢
    omega

theorem physical_change (J : List I) (a b : Pose I) (d : Int) :
    physical J (reading d a.x) (reading d b.p) + physical J (reading d a.p) (reading d b.x) =
      change J a b := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    simp only [physical, hop, reading, change, dist, excess] at ih ⊢
    omega

end FoldBound
