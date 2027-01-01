/-!
Prepend proofs/OrbitForce.lean and pass the result to lean -j1 --stdin. We prove a whole-path error bound
for the scaled integer objective in the orbit-gate reduction. At any
reference schedule satisfying the simultaneous input equations, a competing
schedule pays at least a quarter of the sum of the pose errors in the
unscaled local objective. Both neighbors may supply inputs to a visit.

Vectors are columns. The transition numerator matrices have column sum C.
With a common integer unit for the local variables, messages are in units
8*C times finer. A transfer from u sends A*u, so its physical value is
(A/C)*u/8. Multiply the reduced objective (half the handle bill minus its
constant) by 8*C. Unit prices, the constant and the rail are omitted.

Boundary entries 0 and N+1 are fixed. For the gate take blank ports there,
a launch port for an S-to-A connection and a clipped test at the D end of
a D-to-S contact. Fixed S visits have variable zero. Blank messages have
zero overlap with nonnegative poses. The caller supplies the encoding
and a common scale with the divisibility stated by Ready. One choice for
N visits is U = D*(8*C)^N units of mass one when D clears the launch
probabilities. The fixed launch message is C*U times the distribution. The two
passes construct a feasible reference on that grid. No one fixed grid
is claimed to work for arbitrarily long words. Geometry, arbitrary real
inputs and the language-theoretic reduction remain outside this file.
-/
namespace OrbitPath

open OrbitForce
variable {n : Nat} {C : Int}

def scale (C : Int) (x : Vec n) : Vec n := fun i => 8 * (C * x i)

def join (l r : Vec n) : Vec n := fun i => max (l i) (r i)

theorem scale_total (C : Int) (x : Vec n) :
    total (scale C x) = 8 * (C * total x) := by
  unfold scale
  rw [total_scale, total_scale]

theorem scale_dist (hc : 0 ≤ C) (x y : Vec n) :
    dist (scale C x) (scale C y) = 8 * (C * dist x y) := by
  unfold dist
  rw [← scale_total C (fun i => max (x i - y i) (y i - x i))]
  apply congrArg total
  funext i
  unfold scale
  dsimp only
  rw [Int.max_def (x i - y i)]
  split
  · have le := Int.mul_le_mul_of_nonneg_left (show x i - y i ≤ y i - x i by assumption) hc
    rw [Int.mul_sub, Int.mul_sub] at le
    rw [Int.mul_sub]
    omega
  · have le := Int.mul_le_mul_of_nonneg_left (show y i - x i ≤ x i - y i by omega) hc
    rw [Int.mul_sub, Int.mul_sub] at le
    rw [Int.mul_sub]
    omega

/-- For two incoming messages, each coordinate of the best response is
    the larger message coordinate. Setting a missing message to zero gives
    the zero- and one-input cases on nonnegative vectors. -/
theorem sink_bound (z l r : Vec n) :
    dist z (join l r) ≤ total z - total (join l r) -
      2 * (overlap z l - overlap (join l r) l) -
      2 * (overlap z r - overlap (join l r) r) := by
  unfold join dist overlap
  rw [← total_sub, ← total_sub (fun i => min (z i) (l i)),
      ← total_sub (fun i => min (z i) (r i)), ← total_scale, ← total_scale,
      ← total_sub, ← total_sub]
  apply total_mono
  intro i
  dsimp only
  omega

theorem visit_margin (hc : 0 ≤ C) (x y l r : Vec n) (hy : scale C y = join l r) :
    4 * (C * dist x y) ≤ 4 * (C * total x) - 4 * (C * total y) -
      (overlap (scale C x) l - overlap (scale C y) l) -
      (overlap (scale C x) r - overlap (scale C y) r) := by
  have h := sink_bound (scale C x) l r
  rw [← hy, scale_dist hc, scale_total, scale_total] at h
  omega

/-- What an endpoint sends to the other endpoint of this edge. -/
inductive Port (n : Nat) (C : Int) where
  | fixed (v : Vec n)
  | transfer (a : Matrix n n) (valid : Columns a C)
  | test (b : Vec n) (valid : ∀ j, -C ≤ b j ∧ b j ≤ C) (base cap : Int)

def Port.message (u : Vec n) : Port n C → Vec n
  | .fixed v => v
  | .transfer a _ => push a u
  | .test .. => fun _ => 0

def Port.bonus (u : Vec n) : Port n C → Int
  | .test b _ base cap => min cap (base + score b u)
  | _ => 0

def Port.credit (p : Port n C) (x y : Vec n) :=
  overlap (p.message x) (scale C y) + p.bonus x

theorem Port.change (hc : 0 ≤ C) (p : Port n C) (x u y : Vec n) :
    p.credit x y - p.credit u y ≤ C * dist x u := by
  cases p with
  | fixed v => simpa [credit,message,bonus] using Int.mul_nonneg hc (dist_nonneg x u)
  | transfer a h => simpa [credit,message,bonus] using port_change h x u (scale C y)
  | test b h t cap =>
    have h1 := test_change hc h t cap x u
    simp only [credit,message,bonus]
    omega

structure Link (n : Nat) (C : Int) where
  left : Port n C
  right : Port n C

def gain (e : Link n C) (x y : Vec n) := e.left.credit x y + e.right.credit y x

theorem overlap_swap (x y : Vec n) : overlap x y = overlap y x := by
  unfold overlap
  simp only [Int.min_comm]

/-- Change the sending value first, leaving the receiver at the competing
    pose. Then the remaining change is an exact receiver-side overlap. -/
theorem edge_bound (hc : 0 ≤ C) (e : Link n C) (x y u v : Vec n) :
    gain e x y - gain e u v ≤ C * dist x u + C * dist y v +
      (overlap (scale C x) (e.right.message v) - overlap (scale C u) (e.right.message v)) +
      (overlap (scale C y) (e.left.message u) - overlap (scale C v) (e.left.message u)) := by
  have h1 := e.left.change hc x u y
  have h2 := e.right.change hc y v x
  simp only [gain, Port.credit] at *
  rw [overlap_swap (scale C x), overlap_swap (scale C u),
      overlap_swap (scale C y), overlap_swap (scale C v)]
  omega

abbrev Schedule (n : Nat) := Nat → Vec n
abbrev Links (n : Nat) (C : Int) := Nat → Link n C

/-- A path with N variable slots has edges numbered 0 to N. Edge i joins
    slots i and i+1, with slots 0 and N+1 fixed at the boundary. -/
def cost (e : Links n C) (x : Schedule n) : Nat → Int
  | 0 => -gain (e 0) (x 0) (x 1)
  | i+1 => cost e x i + 4 * (C * total (x (i+1))) - gain (e (i+1)) (x (i+1)) (x (i+2))

def errors (x y : Schedule n) : Nat → Int
  | 0 => 0
  | i+1 => errors x y i + dist (x (i+1)) (y (i+1))

def Agree (x y : Schedule n) (N : Nat) :=
  ∀ i, i < N → x (i+1) = y (i+1)

def Follows (e : Links n C) (y : Schedule n) (N : Nat) :=
  ∀ i, i < N → scale C (y (i+1)) =
    join ((e i).left.message (y i)) ((e (i+1)).right.message (y (i+2)))

/-- At an S visit or any other visit with no input the optimum is zero. -/
theorem no_input {e : Links n C} {y : Schedule n} {N i : Nat} (hc : 0 < C)
    (h : Follows e y N) (hi : i < N)
    (a : ∀ x, (e i).left.message x = fun _ => 0)
    (b : ∀ x, (e (i+1)).right.message x = fun _ => 0) :
    y (i+1) = fun _ => 0 := by
  have h0 := h i hi
  rw [a, b] at h0
  funext j
  have hm := congrFun h0 j
  simp only [scale, join, Int.max_def] at hm
  apply (Int.mul_eq_mul_left_iff (show C ≠ 0 by omega)).mp
  rw [Int.mul_zero]
  omega

theorem errors_nonneg (x y : Schedule n) (N : Nat) : 0 ≤ errors x y N := by
  induction N with
  | zero => exact Int.le_refl _
  | succ i ih =>
    rw [errors]
    exact Int.add_nonneg ih (dist_nonneg _ _)

theorem errors_zero (x y : Schedule n) (N : Nat) : errors x y N = 0 ↔ Agree x y N := by
  induction N with
  | zero => simp [errors, Agree]
  | succ i ih =>
    rw [errors]
    constructor
    · intro h j hj
      have h1 := errors_nonneg x y i
      have h2 := dist_nonneg (x (i+1)) (y (i+1))
      by_cases eq : j = i
      · subst j
        exact (dist_zero _ _).mp (by omega)
      · exact ih.mp (by omega) j (by omega)
    · intro h
      have h1 := ih.mpr (fun j hj => h j (by omega))
      have h2 := (dist_zero _ _).mpr (h i (by omega))
      omega

/-- Contribution from the first slot outside the current prefix. -/
def border (e : Links n C) (x y : Schedule n) (i : Nat) :=
  C * dist (x (i+1)) (y (i+1)) +
    (overlap (scale C (x (i+1))) ((e i).left.message (y i)) -
     overlap (scale C (y (i+1))) ((e i).left.message (y i)))

theorem prefix_margin (hc : 0 ≤ C) (e : Links n C) (x y : Schedule n)
    (start : x 0 = y 0) (N : Nat) (hy : Follows e y N) :
    2 * (C * errors x y N) ≤ cost e x N - cost e y N + border e x y N := by
  induction N with
  | zero =>
    have h := edge_bound hc (e 0) (x 0) (x 1) (y 0) (y 1)
    have d := (dist_zero _ _).mpr start
    rw [d, Int.mul_zero, start] at h
    simp only [errors, cost, border, Int.mul_zero, Nat.zero_add, start]
    omega
  | succ i ih =>
    have prev := ih (fun j hj => hy j (by omega))
    have he := edge_bound hc (e (i+1)) (x (i+1)) (x (i+2)) (y (i+1)) (y (i+2))
    have hv := visit_margin hc (x (i+1)) _ _ _ (hy i (by omega))
    unfold border at prev ⊢
    rw [errors, cost, cost, Int.mul_add C]
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

/-- Any feasible schedule following the message equations certifies the
    global minimum. The bound is simultaneous over all competing slots. -/
theorem global_margin (hc : 0 ≤ C) (e : Links n C) (x y : Schedule n) (N : Nat)
    (start : x 0 = y 0) (stop : x (N+1) = y (N+1)) (hy : Follows e y N) :
    2 * (C * errors x y N) ≤ cost e x N - cost e y N := by
  have h := prefix_margin hc e x y start N hy
  have d := (dist_zero _ _).mpr stop
  unfold border at h
  rw [d, Int.mul_zero, stop] at h
  omega

theorem optimal_agreement (hc : 0 < C) (e : Links n C) (x y : Schedule n) (N : Nat)
    (start : x 0 = y 0) (stop : x (N+1) = y (N+1)) (hy : Follows e y N)
    (opt : cost e x N ≤ cost e y N) : Agree x y N := by
  have h := global_margin (by omega) e x y N start stop hy
  have pos := errors_nonneg x y N
  apply (errors_zero x y N).mp
  by_cases eq : errors x y N = 0
  · exact eq
  · have hp := Int.mul_pos hc (show 0 < errors x y N by omega)
    omega

theorem same_forcing (e : Links n C) (x y : Schedule n) (N : Nat)
    (start : x 0 = y 0) (stop : x (N+1) = y (N+1)) (h : Agree x y N)
    (hy : Follows e y N) : Follows e x N := by
  have eq : ∀ i, i ≤ N+1 → x i = y i := by
    intro i hi
    by_cases ht : i = N+1
    · rw [ht, stop]
    · cases i with
      | zero => exact start
      | succ j => exact h j (by omega)
  intro i hi
  rw [eq i (by omega), eq (i+1) (by omega), eq (i+2) (by omega)]
  exact hy i hi

/-- Additional visit restrictions are allowed if a forced reference is
    feasible, for example a fixed start label at the zero vector. -/
theorem minimum_iff (hc : 0 < C) (e : Links n C) (N : Nat)
    (admit : Schedule n → Prop) (x : Schedule n)
    (ends : ∀ y, admit y → x 0 = y 0 ∧ x (N+1) = y (N+1))
    (reference : ∃ y, admit y ∧ Follows e y N) :
    (∀ y, admit y → cost e x N ≤ cost e y N) ↔ Follows e x N := by
  constructor
  · intro best
    obtain ⟨y, ok, hy⟩ := reference
    obtain ⟨a, b⟩ := ends y ok
    exact same_forcing _ _ _ _ a b (optimal_agreement hc e x y N a b hy (best y ok)) hy
  · intro hx y ha
    obtain ⟨a, b⟩ := ends y ha
    have h := global_margin (by omega) e y x N a.symm b.symm hx
    have hn := Int.mul_nonneg (show 0 ≤ C by omega) (errors_nonneg y x N)
    omega

/-! Construction of a forced reference on a sufficiently fine grid. -/

def zero : Vec n := fun _ => 0

def Silent (p : Port n C) := ∀ x, p.message x = zero

def Grid (C : Int) (k : Nat) (x : Vec n) :=
  ∃ z : Vec n, ∀ i, x i = (8*C)^k * z i

def Small (U : Int) (x : Vec n) :=
  (∀ j, 0 ≤ x j) ∧ 8 * total x ≤ U

/-- A fixed message (launch or blank) is nonnegative, has mass at most
    C*U, and includes N factors of 8*C in the integer representation.
    U is the number of units representing mass one. -/
def Ready (U : Int) (N : Nat) (p : Port n C) :=
  ∀ v, p = .fixed v → (∀ j, 0 ≤ v j) ∧ total v ≤ C*U ∧ Grid C N v

theorem zero_grid (C : Int) (k : Nat) : Grid C k (zero : Vec n) := by
  exact ⟨zero, fun _ => by simp [zero]⟩

theorem zero_small {U : Int} (hu : 0 ≤ U) : Small U (zero : Vec n) := by
  exact ⟨fun _ => Int.le_refl _, by rw [show total (zero : Vec n) = 0 from total_zero]; omega⟩

theorem Grid.weaken {x : Vec n} {k N : Nat} (h : Grid C N x) (hk : k ≤ N) :
    Grid C k x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨fun i => (8*C)^(N-k) * z i, ?_⟩
  intro i
  have add (a : Int) (r s : Nat) : a^(r+s) = a^r * a^s := by
    induction s with
    | zero => rw [show a^0 = 1 by rfl, Int.mul_one]; rfl
    | succ s ih =>
      rw [show r + (s+1) = r+s+1 by omega, Int.pow_succ, ih, Int.pow_succ,
          Int.mul_assoc]
  rw [hz i, ← Int.mul_assoc, ← add, show k + (N-k) = N by omega]

theorem push_grid {x : Vec n} {k : Nat} (a : Matrix n n) (h : Grid C k x) :
    Grid C k (push a x) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨push a z, ?_⟩
  intro i
  unfold push
  rw [← total_scale]
  apply congrArg total
  funext j
  rw [hz j, Int.mul_left_comm]

def Port.pass (p : Port n C) (x : Vec n) : Vec n := fun i => p.message x i / (8*C)

theorem message_ready {U : Int} {N k : Nat} (hc : 0 < C) (hu : 0 ≤ U)
    (p : Port n C) (hp : Ready U N p) (hk : k ≤ N)
    (x : Vec n) (hx : Small U x) (hg : Grid C k x) :
    (∀ j, 0 ≤ p.message x j) ∧ total (p.message x) ≤ C*U ∧ Grid C k (p.message x) := by
  cases p with
  | fixed v =>
    obtain ⟨a,b,c⟩ := hp v rfl
    exact ⟨a,b,c.weaken hk⟩
  | test b h t cap =>
    change (∀ j, 0 ≤ (zero : Vec n) j) ∧ total (zero : Vec n) ≤ C*U ∧ Grid C k (zero : Vec n)
    have h0 := Int.mul_nonneg (show 0 ≤ C by omega) hu
    exact ⟨fun _ => Int.le_refl _, by rw [show total (zero : Vec n) = 0 from total_zero]; exact h0, zero_grid C k⟩
  | transfer a h =>
    refine ⟨push_nonneg h hx.1, ?_, push_grid a hg⟩
    change total (push a x) ≤ C*U
    rw [push_mass h]
    have hm := hx.2
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

theorem pass_ready {U : Int} {N k : Nat} (hc : 0 < C) (hu : 0 ≤ U)
    (p : Port n C) (hp : Ready U N p) (hk : k+1 ≤ N)
    (x : Vec n) (hx : Small U x) (hg : Grid C (k+1) x) :
    scale C (p.pass x) = p.message x ∧ Small U (p.pass x) ∧ Grid C k (p.pass x) := by
  obtain ⟨hn, hm, z, hz⟩ := message_ready hc hu p hp hk x hx hg
  have exactPass (i : Fin n) : p.pass x i = (8*C)^k * z i := by
    unfold Port.pass
    rw [hz i, Int.pow_succ, Int.mul_comm ((8*C)^k), Int.mul_assoc,
        Int.mul_ediv_cancel_left _ (by omega)]
  have he : scale C (p.pass x) = p.message x := by
    funext i
    unfold scale
    rw [exactPass, hz i, Int.pow_succ, Int.mul_comm ((8*C)^k) (8*C),
        ← Int.mul_assoc 8 C, Int.mul_assoc (8*C)]
  rw [← he] at hm hn
  rw [scale_total] at hm
  refine ⟨he, ⟨?_, ?_⟩, z, exactPass⟩
  · intro j
    have tmp := hn j
    unfold scale at tmp
    apply Int.le_of_mul_le_mul_left _ hc
    rw [Int.mul_zero]
    omega
  · rw [Int.mul_left_comm] at hm
    exact Int.le_of_mul_le_mul_left hm hc

/-- Each edge has at most one nonblank transfer direction. -/
structure Routed (e : Links n C) (U : Int) (N : Nat) : Prop where
  ready : ∀ i, i ≤ N → Ready U N (e i).left ∧ Ready U N (e i).right
  oriented : ∀ i, i ≤ N → Silent (e i).left ∨ Silent (e i).right

def scan (p : Nat → Port n C) : Schedule n
  | 0 => zero
  | i+1 => (p i).pass (scan p i)

theorem scan_ready {U : Int} {N : Nat} (hc : 0 < C) (hu : 0 ≤ U)
    (p : Nat → Port n C) (hp : ∀ i, i < N → Ready U N (p i))
    (i : Nat) (hi : i ≤ N) :
    Small U (scan p i) ∧ Grid C (N-i) (scan p i) := by
  induction i with
  | zero => exact ⟨zero_small hu, zero_grid C _⟩
  | succ i ih =>
    obtain ⟨hs, hg⟩ := ih (by omega)
    rw [show N-i = N-(i+1)+1 by omega] at hg
    exact (pass_ready hc hu _ (hp i hi) (by omega) _ hs hg).2

theorem scan_message {U : Int} {N : Nat} (hc : 0 < C) (hu : 0 ≤ U)
    (p : Nat → Port n C) (hp : ∀ i, i < N → Ready U N (p i))
    (i : Nat) (hi : i < N) :
    scale C (scan p (i+1)) = (p i).message (scan p i) := by
  obtain ⟨hs,hg⟩ := scan_ready hc hu p hp i (by omega)
  rw [show N-i = N-(i+1)+1 by omega] at hg
  exact (pass_ready hc hu _ (hp i hi) (by omega) _ hs hg).1

theorem scan_silent (p : Nat → Port n C) (i : Nat) (h : Silent (p i)) :
    scan p (i+1) = zero := by
  funext j
  simp only [scan,Port.pass,h _,zero,Int.zero_ediv]

def forward (e : Links n C) (i : Nat) := (e i).left
def backward (e : Links n C) (N i : Nat) := (e (N-i)).right

def sweep (e : Links n C) (N : Nat) : Schedule n :=
  fun i => join (scan (forward e) i) (scan (backward e N) (N+1-i))

theorem Routed.front {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N) :
    ∀ i, i < N → Ready U N (forward e i) :=
  fun i hi => (h.ready i (by omega)).1

theorem Routed.back {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N) :
    ∀ i, i < N → Ready U N (backward e N i) :=
  fun i _ => (h.ready (N-i) (by omega)).2

theorem blank_right {U : Int} {x : Vec n} (h : Small U x) : join x zero = x := by
  funext i
  have h0 := h.1 i
  unfold join zero
  omega

theorem blank_left {U : Int} {x : Vec n} (h : Small U x) : join zero x = x := by
  funext i
  have h0 := h.1 i
  unfold join zero
  omega

theorem sweep_left {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (i : Nat) (hi : i < N) :
    scale C (scan (forward e) (i+1)) = (e i).left.message (sweep e N i) := by
  rw [scan_message hc hu _ h.front i hi]
  unfold forward sweep
  cases h.oriented i (by omega) with
  | inl silent => rw [silent _, silent _]
  | inr silent =>
    have a : Silent (backward e N (N-i)) := by
      unfold backward
      rw [show N-(N-i) = i by omega]
      exact silent
    have hs := (scan_ready hc hu _ h.front i (by omega)).1
    rw [show N+1-i = N-i+1 by omega, scan_silent _ _ a, blank_right hs]
    rfl

theorem sweep_right {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (i : Nat) (hi : i < N) :
    scale C (scan (backward e N) (N-i)) =
      (e (i+1)).right.message (sweep e N (i+2)) := by
  let j := N-(i+1)
  have hj : j < N := by dsimp only [j]; omega
  have key : backward e N j = (e (i+1)).right := by
    unfold backward
    rw [show N-j = i+1 by dsimp only [j]; omega]
  rw [show N-i = j+1 by dsimp only [j]; omega, scan_message hc hu _ h.back j hj, key]
  unfold sweep
  rw [show N+1-(i+2) = j by dsimp only [j]; omega]
  cases h.oriented (i+1) hi with
  | inl silent =>
    have a : Silent (forward e (i+1)) := silent
    have hs := (scan_ready hc hu _ h.back j (by omega)).1
    rw [scan_silent _ _ a, blank_left hs]
  | inr silent => rw [silent _, silent _]

theorem scale_join (hc : 0 ≤ C) (l r : Vec n) :
    scale C (join l r) = join (scale C l) (scale C r) := by
  funext i
  simp only [scale,join]
  rw [Int.max_def (l i)]
  split
  · have hh := Int.mul_le_mul_of_nonneg_left (show l i ≤ r i by assumption) hc
    omega
  · have hh := Int.mul_le_mul_of_nonneg_left (show r i ≤ l i by omega) hc
    omega

theorem sweep_follows {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) : Follows e (sweep e N) N := by
  intro i hi
  rw [← sweep_left h hc hu i hi, ← sweep_right h hc hu i hi]
  unfold sweep
  rw [show N+1-(i+1) = N-i by omega, scale_join (by omega)]

/-- The constructed schedule never uses more than 1/4 of the subprobability
    allowance, including a sink receiving two independently moving inputs. -/
theorem sweep_feasible {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (i : Nat) (hi : i < N) :
    (∀ j, 0 ≤ sweep e N (i+1) j) ∧ 4 * total (sweep e N (i+1)) ≤ U := by
  let l := scan (forward e) (i+1)
  let r := scan (backward e N) (N+1-(i+1))
  obtain ⟨hl,ml⟩ : Small U l := (scan_ready hc hu _ h.front (i+1) hi).1
  obtain ⟨hr,mr⟩ : Small U r := (scan_ready hc hu _ h.back (N+1-(i+1)) (by omega)).1
  change (∀ j, 0 ≤ join l r j) ∧ 4 * total (join l r) ≤ U
  constructor
  · intro j
    have := hl j
    unfold join
    omega
  · have hsum : total (join l r) ≤ total l + total r := by
      rw [← total_add]
      apply total_mono
      intro j
      have a := hl j
      have b := hr j
      simp only [join]
      omega
    omega

def Admissible (U : Int) (N : Nat) (x : Schedule n) :=
  x 0 = zero ∧ x (N+1) = zero ∧
    ∀ i, i < N → (∀ j, 0 ≤ x (i+1) j) ∧ total (x (i+1)) ≤ U

theorem sweep_admitted {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (hs : Silent (e 0).right) (ht : Silent (e N).left) :
    Admissible U N (sweep e N) := by
  refine ⟨?_, ?_, ?_⟩
  · have a : Silent (backward e N N) := by simpa [backward] using hs
    unfold sweep
    rw [Nat.sub_zero, scan_silent _ _ a, scan, blank_left (zero_small hu)]
  · have b : Silent (forward e N) := ht
    unfold sweep
    rw [Nat.sub_self, scan_silent _ _ b, scan, blank_left (zero_small hu)]
  · intro i hi
    obtain ⟨hn, hm⟩ := sweep_feasible h hc hu i hi
    exact ⟨hn, by omega⟩

/-- On the stated fine grid every global minimizer must obey the local
    equations, and any feasible schedule satisfying them is optimal. -/
theorem global_forcing {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (hs : Silent (e 0).right) (ht : Silent (e N).left)
    (x : Schedule n) (hx : Admissible U N x) :
    (∀ y, Admissible U N y → cost e x N ≤ cost e y N) ↔ Follows e x N := by
  apply minimum_iff hc e N (Admissible U N) x
  · intro y hy
    exact ⟨hx.1.trans hy.1.symm, hx.2.1.trans hy.2.1.symm⟩
  · exact ⟨sweep e N, sweep_admitted h hc hu hs ht, sweep_follows h hc hu⟩

/-- The output of the two passes is unique on the N actual visits. -/
theorem sweep_unique {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (hs : Silent (e 0).right) (ht : Silent (e N).left)
    (x : Schedule n) (hx : Admissible U N x) :
    cost e x N ≤ cost e (sweep e N) N ↔ Agree x (sweep e N) N := by
  have hy := sweep_admitted h hc hu hs ht
  have start := hx.1.trans hy.1.symm
  have stop := hx.2.1.trans hy.2.1.symm
  have follows := sweep_follows h hc hu
  constructor
  · exact optimal_agreement hc _ _ _ _ start stop follows
  · intro agree
    exact (global_forcing h hc hu hs ht x hx).mpr
      (same_forcing _ _ _ _ start stop agree follows) _ hy

/-! Raising the test cap, keeping every other parameter fixed. -/

def Port.raiseBy (step : Int) : Port n C → Port n C
  | .test b h base cap => .test b h base (cap + step)
  | p => p

def Port.saving (step : Int) (x : Vec n) : Port n C → Int
  | .test b _ base cap => max 0 (min step (base + score b x - cap))
  | _ => 0

theorem test_saving {U : Int} (hc : 0 ≤ C) (hu : 0 ≤ U) (x : Vec n)
    (hx : ∀ i, 0 ≤ x i) (hm : total x ≤ U)
    {b : Vec n} (h : ∀ i, -C ≤ b i ∧ b i ≤ C) (base : Int) :
    Port.saving (C*U) x (.test b h base base) = max 0 (score b x) := by
  have cap : score b x ≤ C*U := by
    apply Int.le_trans _ (Int.mul_le_mul_of_nonneg_left hm hc)
    rw [← total_scale]
    exact total_mono (fun i => Int.mul_le_mul_of_nonneg_right (h i).2 (hx i))
  have hn := Int.mul_nonneg hc hu
  simp only [Port.saving]
  omega

theorem Port.raised_message (p : Port n C) (step : Int) (x : Vec n) :
    (p.raiseBy step).message x = p.message x := by cases p <;> rfl

theorem Port.raised_credit {step : Int} (hs : 0 ≤ step) (p : Port n C) (x y : Vec n) :
    (p.raiseBy step).credit x y - p.credit x y = p.saving step x := by
  cases p <;> simp only [credit, message, raiseBy, bonus, saving] <;> omega

def raised (e : Links n C) (step : Int) : Links n C :=
  fun i => ⟨(e i).left.raiseBy step, (e i).right.raiseBy step⟩

def saved (e : Links n C) (step : Int) (x : Schedule n) : Nat → Int
  | 0 => (e 0).left.saving step (x 0) + (e 0).right.saving step (x 1)
  | i+1 => saved e step x i + (e (i+1)).left.saving step (x (i+1)) +
      (e (i+1)).right.saving step (x (i+2))

theorem path_savings {step : Int} (hs : 0 ≤ step) (e : Links n C) (x : Schedule n)
    (N : Nat) : cost e x N - cost (raised e step) x N = saved e step x N := by
  induction N with
  | zero =>
    have a := (e 0).left.raised_credit hs (x 0) (x 1)
    have b := (e 0).right.raised_credit hs (x 1) (x 0)
    simp only [cost, raised, gain, saved]
    omega
  | succ i ih =>
    have a := (e (i+1)).left.raised_credit hs (x (i+1)) (x (i+2))
    have b := (e (i+1)).right.raised_credit hs (x (i+2)) (x (i+1))
    rw [cost, cost, saved]
    simp only [gain,raised] at ih ⊢
    omega

/-- A single feasible sweep attains both minimum bills, whose difference
    is the sum of the test savings accumulated along the path. -/
theorem shared_optimum {e : Links n C} {U : Int} {N : Nat} (h : Routed e U N)
    (hc : 0 < C) (hu : 0 ≤ U) (hs : Silent (e 0).right) (ht : Silent (e N).left)
    {step : Int} (hstep : 0 ≤ step) :
    let y := sweep e N
    Admissible U N y ∧
    (∀ x, Admissible U N x → cost e y N ≤ cost e x N ∧
      cost (raised e step) y N ≤ cost (raised e step) x N) ∧
    cost e y N - cost (raised e step) y N = saved e step y N := by
  dsimp only
  have ok := sweep_admitted h hc hu hs ht
  have valid := sweep_follows h hc hu
  have lift : Follows (raised e step) (sweep e N) N := by
    simpa only [Follows,raised,Port.raised_message] using valid
  refine ⟨ok, ?_, path_savings hstep e _ _⟩
  intro x hx
  have base := (global_forcing h hc hu hs ht _ ok).mpr valid x hx
  have a := hx.1.trans ok.1.symm
  have b := hx.2.1.trans ok.2.1.symm
  have gap := global_margin (by omega) _ x _ _ a b lift
  have hn := Int.mul_nonneg (show 0 ≤ C by omega) (errors_nonneg x (sweep e N) N)
  exact ⟨base, by omega⟩

end OrbitPath
