prelude
import Init

/-!
Finite variation certificates for ordered roof gates.

Values are integers after clearing a common denominator. A trace is
an initial point followed by a finite list of later observations.
Consecutive points can split the physical path at every shaft event,
or certify just a lower bound by a selected ordered sample.

We prove two lower bounds. Ordered heights suffice without progress
data. With shaft data the peaks can be marked in ANY order and one
retains the full cost of all progress reversals as well. Continuity,
existence of the geometric visits, and construction of a continuous
choice of mark time are separate from the finite arithmetic.
-/

namespace RoofGates

def gap (x y : Int) : Int := (x-y).natAbs

variable {P : Type}

def walk (f : P → Int) : P → List P → Int
  | _, [] => 0
  | x, y::ys => gap (f x) (f y) + walk f y ys

def finish : P → List P → P
  | x, [] => x
  | _, y::ys => finish y ys

def retreat (f : P → Int) : P → List P → Int
  | _, [] => 0
  | x, y::ys => max 0 (f x - f y) + retreat f y ys

theorem retreat_nonneg (f : P → Int) (x : P) (xs : List P) : 0 ≤ retreat f x xs := by
  induction xs generalizing x with
  | nil => exact Int.le_refl _
  | cons y ys ih => rw [retreat]; have := ih y; omega

theorem accounting (f : P → Int) (x : P) (xs : List P) :
    walk f x xs = f (finish x xs) - f x + 2*retreat f x xs := by
  induction xs generalizing x with
  | nil => simp [walk,finish,retreat]
  | cons y ys ih =>
    rw [walk,finish,retreat,ih]
    unfold gap
    omega

theorem direct (f : P → Int) (x : P) (xs : List P) :
    gap (f x) (f (finish x xs)) ≤ walk f x xs := by
  induction xs generalizing x with
  | nil => simp [walk,finish,gap]
  | cons y ys ih =>
    have h := ih y
    rw [walk,finish]
    unfold gap at h ⊢
    omega

theorem via {x y : P} {xs : List P} (f : P → Int) (hit : y ∈ xs) :
    gap (f x) (f y) + gap (f y) (f (finish x xs)) ≤ walk f x xs := by
  induction xs generalizing x with
  | nil => simp at hit
  | cons z zs ih =>
    rw [walk,finish]
    rcases List.mem_cons.mp hit with rfl | later
    · exact Int.add_le_add_left (direct f _ _) _
    · have h := ih (x := z) later
      unfold gap at h ⊢
      omega

theorem refinement {xs ys : List P} (f : P → Int) (x : P) (sub : xs.Sublist ys) :
    walk f x xs ≤ walk f x ys := by
  induction sub generalizing x with
  | slnil => exact Int.le_refl _
  | @cons xs ys z _ ih =>
    rw [walk]
    apply Int.le_trans (ih x)
    cases ys with
    | nil => simp only [walk,gap]; omega
    | cons y ys =>
      rw [walk,walk]
      unfold gap
      omega
  | @cons₂ xs ys z _ ih =>
    rw [walk,walk]
    exact Int.add_le_add_left (ih z) _

/-- A charged gate contributes its required height. Every actual
    sampled top is allowed to be higher. -/
structure Gate where
  atS : Int
  roof : Int
  used : Bool
  positive : 0 < roof

def fee (g : Gate) := if g.used then g.roof else 0

theorem fee_nonneg (g : Gate) : 0 ≤ fee g := by
  have := g.positive
  unfold fee
  split <;> omega

def total : List P → (P → Int) → Int
  | [], _ => 0
  | g::gs, f => f g + total gs f

def span (D : Int) (gs : List Gate) := (gs.length : Int)*(2*D)
def price (D : Int) (gs : List Gate) := span D gs + 2*total gs fee

variable {D B : Int} {gs : List Gate}

def visits (D : Int) (top : Gate → Int) : List Gate → List Int
  | [] => []
  | g::rest => 0 :: top g :: 0 :: (-D) :: visits D top rest

theorem visit_cost (depth : 0 < D) (top : Gate → Int)
    (h : ∀ g ∈ gs, 0 ≤ top g) :
    walk id (-D) (visits D top gs) = span D gs + 2*total gs top := by
  induction gs with
  | nil => simp [walk,visits,span,total]
  | cons g gs ih =>
    have pos := h g (by simp)
    have tail := ih (fun j hj => h j (by simp [hj]))
    rw [visits,walk,walk,walk,walk,tail]
    simp only [span, total, List.length_cons, Int.ofNat_succ, Int.add_mul,
      Int.one_mul, id_eq, gap]
    omega

theorem total_mono {gs : List P} {f h : P → Int} (le : ∀ g ∈ gs, f g ≤ h g) :
    total gs f ≤ total gs h := by
  induction gs with
  | nil => exact Int.le_refl _
  | cons g gs ih =>
    exact Int.add_le_add (le g (by simp)) (ih (fun j hj => le j (by simp [hj])))

theorem ordered_lower (depth : 0 < D) (top : Gate → Int)
    (paid : ∀ g ∈ gs, fee g ≤ top g) {trace : List Int}
    (ordered : (visits D top gs).Sublist trace) :
    price D gs ≤ walk id (-D) trace := by
  have lb := refinement id (-D) ordered
  rw [visit_cost depth top (fun g h => Int.le_trans (fee_nonneg g) (paid g h))] at lb
  have := total_mono paid
  unfold price
  omega

theorem ideal_heights (depth : 0 < D) (gs : List Gate) :
    walk id (-D) (visits D fee gs) = price D gs :=
  visit_cost depth fee (fun g _ => fee_nonneg g)

/-! Local shaft data and a stronger, order-independent certificate. -/

structure Point where
  s : Int
  z : Int

/-- A shaft starts at progress L, has length D and rises or falls.
    Chamber or connector intervals instead have constant progress. -/
def shaft (D L : Int) (up : Bool) (p : Point) :=
  L ≤ p.s ∧ p.s ≤ L+D ∧ p.z = (if up then p.s-L-D else L-p.s)

def link (D : Int) (p q : Point) :=
  p.s = q.s ∨ ∃ L up, shaft D L up p ∧ shaft D L up q

def Trace (D : Int) : Point → List Point → Prop
  | _, [] => True
  | p,q::qs => link D p q ∧ Trace D q qs

def lift (g : Gate) (p : Point) := if p.s = g.atS then max 0 p.z else 0

def distinct (gs : List Gate) := (gs.map Gate.atS).Nodup

def charge (gs : List Gate) (p q : Point) :=
  total gs (fun g => gap (lift g p) (lift g q))

variable {p q : Point} {path : List Point}

theorem lift_zero (gs : List Gate) {p q : Point}
    (a : p.z ≤ 0) (b : q.z ≤ 0) : charge gs p q = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    unfold charge at ih ⊢
    rw [total, ih]
    simp [lift, Int.max_eq_left a, Int.max_eq_left b, gap]

private theorem away (same : p.s = q.s) (miss : p.s ∉ gs.map Gate.atS) :
    charge gs p q = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.mem_cons] at miss
    have a : p.s ≠ g.atS := fun h => miss (Or.inl h)
    have b : q.s ≠ g.atS := same ▸ a
    have rest := ih (fun h => miss (Or.inr h))
    unfold charge at rest ⊢
    rw [total,rest]
    simp [lift,a,b,gap]

theorem fixed_progress (same : p.s = q.s) (unique : distinct gs) :
    charge gs p q ≤ gap p.z q.z := by
  induction gs with
  | nil => simp [charge,total,gap]; omega
  | cons g gs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [charge,total]
    by_cases here : p.s = g.atS
    · have rest := away (gs := gs) same (by rw [here]; exact fresh)
      unfold charge at rest
      rw [rest]
      have also : q.s = g.atS := same.symm.trans here
      simp [lift,here,also,gap]
      omega
    · have miss : q.s ≠ g.atS := fun h => here (same.trans h)
      have zero : gap (lift g p) (lift g q) = 0 := by simp [lift,here,miss,gap]
      rw [zero,Int.zero_add]
      exact ih tail

/-- A vertical displacement pays for progress and all positive roof
    displacements at once. Different roofs cannot charge the same unit. -/
theorem local_price (unique : distinct gs) (leg : link D p q) :
    gap p.s q.s + charge gs p q ≤ gap p.z q.z := by
  rcases leg with same | ⟨L,up,a,b⟩
  · rw [show gap p.s q.s = 0 by simp [gap,same],Int.zero_add]
    exact fixed_progress same unique
  · unfold shaft at a b
    cases up <;> simp only [Bool.false_eq_true, if_true, if_false] at a b <;>
      rw [lift_zero gs (by omega) (by omega)] <;> unfold gap <;> omega

private theorem sum_add (gs : List Gate) (f g : Gate → Int) :
    total gs (fun i => f i + g i) = total gs f + total gs g := by
  induction gs with
  | nil => rfl
  | cons a gs ih => simp only [total,ih]; omega

private theorem sum_zero (gs : List Gate) : total gs (fun _ => 0) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [total,ih]; rfl

theorem simultaneous (unique : distinct gs) (ok : Trace D p path) :
    walk Point.s p path + total gs (fun g => walk (lift g) p path) ≤ walk Point.z p path := by
  induction path generalizing p with
  | nil => simp only [walk,sum_zero]; omega
  | cons q qs ih =>
    have bound := local_price unique ok.1
    have sub := ih ok.2
    unfold charge at bound
    simp only [walk,sum_add]
    omega

def Forced (path : List Point) (g : Gate) :=
  g.used = true → ∃ v ∈ path, v.s = g.atS ∧ g.roof ≤ v.z

def Endpoints (D : Int) (gs : List Gate) (p : Point) (path : List Point) :=
  p.s = 0 ∧ p.z = -D ∧ (finish p path).s = span D gs ∧ (finish p path).z = -D

theorem pays (a : p.z ≤ 0) (b : (finish p path).z ≤ 0) {g : Gate}
    (hit : Forced path g) : 2*fee g ≤ walk (lift g) p path := by
  by_cases yes : g.used = true
  · obtain ⟨v,mem,atRoof,high⟩ := hit yes
    have h := via (x := p) (lift g) mem
    have positive := g.positive
    have z : lift g p = 0 := by simp [lift,Int.max_eq_left a]
    have e : lift g (finish p path) = 0 := by simp [lift,Int.max_eq_left b]
    have mid : lift g v = v.z := by
      simp [lift,atRoof,Int.max_eq_right (show 0 ≤ v.z by omega)]
    rw [z,e,mid] at h
    rw [fee,if_pos yes]
    unfold gap at h
    omega
  · have h := direct (lift g) p path
    rw [fee,if_neg yes]
    unfold gap at h
    omega

private theorem doubled (gs : List Gate) : total gs (fun g => 2*fee g) = 2*total gs fee := by
  induction gs with
  | nil => rfl
  | cons g gs ih => rw [total,total,ih]; omega

/-- Even an unordered collection of peak witnesses suffices. -/
theorem roof_bound (depth : 0 < D) (unique : distinct gs)
    (ok : Trace D p path) (ends : Endpoints D gs p path)
    (hits : ∀ g ∈ gs, Forced path g) :
    walk Point.s p path + 2*total gs fee ≤ walk Point.z p path := by
  obtain ⟨_,a,_,b⟩ := ends
  have peaks := total_mono (gs := gs) (fun g h =>
    pays (p := p) (by omega) (by omega) (hits g h))
  rw [doubled] at peaks
  have := simultaneous unique ok
  omega

theorem with_reversals (depth : 0 < D) (unique : distinct gs)
    (ok : Trace D p path) (ends : Endpoints D gs p path)
    (hits : ∀ g ∈ gs, Forced path g) :
    price D gs + 2*retreat Point.s p path ≤ walk Point.z p path := by
  have h := roof_bound depth unique ok ends hits
  rw [accounting, ends.1, ends.2.2.1] at h
  unfold price
  omega

theorem budget (depth : 0 < D) (unique : distinct gs)
    (ok : Trace D p path) (ends : Endpoints D gs p path)
    (hits : ∀ g ∈ gs, Forced path g)
    (cap : walk Point.z p path ≤ span D gs + 2*B) :
    total gs fee + retreat Point.s p path ≤ B ∧ total gs fee ≤ B := by
  have h := with_reversals depth unique ok ends hits
  unfold price at h
  have := retreat_nonneg Point.s p path
  omega

theorem backtracking (start : p.s = 0) {L : Int} (stop : (finish p path).s = L)
    (cap : walk Point.s p path ≤ L + 2*B) : retreat Point.s p path ≤ B := by
  rw [accounting,start,stop] at cap
  omega

theorem pair_drop {u v : P} {x : P} {xs : List P} (f : P → Int)
    (order : [u,v].Sublist (x::xs)) : f u - f v ≤ retreat f x xs := by
  induction xs generalizing x u with
  | nil => have := order.length_le; simp at this
  | cons y ys ih =>
    rw [retreat]
    cases order with
    | cons _ later =>
      have := ih later
      omega
    | cons₂ _ later =>
      have mem := List.singleton_sublist.mp later
      rcases List.mem_cons.mp mem with eq | found
      · subst v
        have := retreat_nonneg f y ys
        omega
      have h := ih (x := y) (List.Sublist.cons₂ y (List.singleton_sublist.mpr found))
      omega

/-! Continuous marks use the following finite inequalities. Values in
    the middle third of a shaft bracket the average in time. The mark
    can lie outside that middle third, but stays in the open middle half. -/

def band (L D s : Int) := 3*L+D ≤ 3*s ∧ 3*s ≤ 3*L+2*D
def inside (L D s : Int) := 4*L+D < 4*s ∧ 4*s < 4*L+3*D

theorem bracket {L x y z : Int} (small : 12*B < D) (lo : band L D x)
    (hi : band L D z) (a : x-y ≤ B) (b : y-z ≤ B) : inside L D y := by
  unfold band at lo hi
  unfold inside
  omega

theorem sampled_mark {L : Int} {a m b : Point} (small : 12*B < D)
    (limit : retreat Point.s p path ≤ B) (lo : band L D a.s) (hi : band L D b.s)
    (prior : [a,m].Sublist (p::path)) (later : [m,b].Sublist (p::path)) :
    inside L D m.s :=
  bracket small lo hi (Int.le_trans (pair_drop _ prior) limit)
    (Int.le_trans (pair_drop _ later) limit)

/-- A variation bound tested on the four times start,u,v,end
    suffices for the backtracking bound, even for an infinite time set. -/
theorem four_times {L x y : Int}
    (bound : gap 0 x + gap x y + gap y L ≤ L + 2*B) : x-y ≤ B := by
  unfold gap at bound
  omega

variable {time prog weight : P → Int} {L R : Int} {m u v : P} {points : List P}

def NoDrop (time prog : P → Int) (B : Int) :=
  ∀ u v, time u ≤ time v → prog u - prog v ≤ B

def Bracketed (time prog : P → Int) (L D : Int) (m : P) :=
  ∃ a b, time a ≤ time m ∧ time m ≤ time b ∧
    band L D (prog a) ∧ band L D (prog b)

theorem mark_inside (drop : NoDrop time prog B) (small : 12*B < D)
    (mark : Bracketed time prog L D m) : inside L D (prog m) := by
  obtain ⟨a,b,l,r,lo,hi⟩ := mark
  exact bracket small lo hi (drop a m l) (drop m b r)

theorem band_order (drop : NoDrop time prog B) (small : 12*B < D)
    (next : L+D ≤ R) (left : band L D (prog u)) (right : band R D (prog v)) :
    time u < time v := by
  unfold band at left right
  by_cases rev : time v ≤ time u
  · have := drop v u rev
    omega
  · omega

theorem mark_order (drop : NoDrop time prog B) (small : 12*B < D)
    (next : L+D ≤ R) (left : Bracketed time prog L D u)
    (right : Bracketed time prog R D v) : time u < time v := by
  obtain ⟨_,a,_,l,_,past⟩ := left
  obtain ⟨b,_,r,_,future,_⟩ := right
  have := band_order drop small next past future
  omega

theorem between_marks (drop : NoDrop time prog B) (small : 12*B < D)
    (left : Bracketed time prog L D u) (right : Bracketed time prog (L+D) D v)
    (a : time u ≤ time m) (b : time m ≤ time v) :
    L < prog m ∧ prog m < L+2*D := by
  have l := mark_inside drop small left
  have r := mark_inside drop small right
  have := drop u m a
  have := drop m v b
  unfold inside at l r
  omega

private theorem scale_total (c : Int) (f : P → Int) (xs : List P) :
    total xs (fun x => f x*c) = total xs f*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total,total,ih,Int.add_mul]

/-- A finite version of the triangular-bump time average. The proof
    needs only nonnegative weights supported in the selected band. -/
theorem average_bracket (nonneg : ∀ t ∈ points, 0 ≤ weight t)
    (support : ∀ t ∈ points, 0 < weight t → band L D (prog t))
    (pos : 0 < total points weight)
    (average : total points (fun t => weight t*time t) = total points weight*time m) :
    Bracketed time prog L D m := by
  have before : ∃ a ∈ points, 0 < weight a ∧ time a ≤ time m := by
    apply Classical.byContradiction
    intro none
    have h : total points (fun t => weight t*(time m+1)) ≤
        total points (fun t => weight t*time t) := by
      apply total_mono
      intro t ht
      by_cases live : 0 < weight t
      · have far : ¬ time t ≤ time m := fun e => none ⟨t,ht,live,e⟩
        exact Int.mul_le_mul_of_nonneg_left (by omega) (nonneg t ht)
      · have := nonneg t ht
        rw [show weight t = 0 by omega,Int.zero_mul,Int.zero_mul]
        omega
    rw [scale_total,average,Int.mul_add,Int.mul_one] at h
    omega
  have after : ∃ b ∈ points, 0 < weight b ∧ time m ≤ time b := by
    apply Classical.byContradiction
    intro none
    have h : total points (fun t => weight t*time t) ≤
        total points (fun t => weight t*(time m-1)) := by
      apply total_mono
      intro t ht
      by_cases live : 0 < weight t
      · have far : ¬ time m ≤ time t := fun e => none ⟨t,ht,live,e⟩
        exact Int.mul_le_mul_of_nonneg_left (by omega) (nonneg t ht)
      · have := nonneg t ht
        rw [show weight t = 0 by omega,Int.zero_mul,Int.zero_mul]
        omega
    rw [average,scale_total,Int.mul_sub,Int.mul_one] at h
    omega
  obtain ⟨a,ha,pa,le⟩ := before
  obtain ⟨b,hb,pb,ge⟩ := after
  exact ⟨a,b,le,ge,support a ha pa,support b hb pb⟩

/-! Converse at the level of shaft and roof samples. -/

def Aligned (D : Int) : Int → List Gate → Prop
  | _, [] => True
  | L, g::rest => g.atS = L+D ∧ Aligned D (L+2*D) rest

def base (D L : Int) : Point := ⟨L,-D⟩

def route (D : Int) : Int → List Gate → List Point
  | _, [] => []
  | L, g::rest =>
    ⟨L+D,0⟩ :: ⟨L+D,fee g⟩ :: ⟨L+D,0⟩ :: base D (L+2*D) ::
      route D (L+2*D) rest

theorem aligned_after (depth : 0 < D) (order : Aligned D L gs) :
    ∀ g ∈ gs, L < g.atS := by
  induction gs generalizing L with
  | nil => simp
  | cons g gs ih =>
    intro t ht
    obtain ⟨eq,more⟩ := order
    rcases List.mem_cons.mp ht with rfl | mem
    · omega
    have := ih more _ mem
    omega

theorem aligned_distinct (depth : 0 < D) (order : Aligned D L gs) : distinct gs := by
  induction gs generalizing L with
  | nil => simp [distinct]
  | cons g gs ih =>
    obtain ⟨eq,more⟩ := order
    refine List.nodup_cons.mpr ⟨?_,ih more⟩
    intro mem
    obtain ⟨q,hq,e⟩ := List.mem_map.mp mem
    have := aligned_after depth more q hq
    omega

theorem route_trace (depth : 0 < D) (L : Int) (gs : List Gate) :
    Trace D (base D L) (route D L gs) := by
  induction gs generalizing L with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨Or.inr ⟨L,true,?_,?_⟩, Or.inl rfl, Or.inl rfl,
      Or.inr ⟨L+D,false,?_,?_⟩, ih (L+2*D)⟩ <;>
      simp [shaft,base] <;> omega

theorem route_hits (order : Aligned D L gs) :
    ∀ g ∈ gs, Forced (route D L gs) g := by
  induction gs generalizing L with
  | nil => simp
  | cons g gs ih =>
    intro t mem active
    obtain ⟨eq,more⟩ := order
    rcases List.mem_cons.mp mem with e | later
    · subst t
      exact ⟨⟨L+D,fee g⟩, by simp [route], eq.symm, by simp [fee,active]⟩
    · obtain ⟨v,hv,hit⟩ := ih more t later active
      exact ⟨v,by simp [route,hv],hit⟩

theorem route_finish (D L : Int) (gs : List Gate) :
    finish (base D L) (route D L gs) = base D (L+span D gs) := by
  induction gs generalizing L with
  | nil => simp [route,finish,span]
  | cons g gs ih =>
    simp only [route,finish,ih,span,List.length_cons,Int.ofNat_succ,Int.add_mul,Int.one_mul]
    congr 1
    omega

theorem route_cost (depth : 0 < D) (L : Int) (gs : List Gate) :
    walk Point.z (base D L) (route D L gs) = price D gs := by
  induction gs generalizing L with
  | nil => simp [route,walk,price,span,total]
  | cons g gs ih =>
    have := fee_nonneg g
    simp only [route,walk,ih,price,span,total,List.length_cons,Int.ofNat_succ,
      Int.add_mul,Int.one_mul,gap]
    simp only [base]
    omega

theorem affordable_iff (depth : 0 < D) (order : Aligned D 0 gs) :
    (∃ path, Trace D (base D 0) path ∧ Endpoints D gs (base D 0) path ∧
        (∀ g ∈ gs, Forced path g) ∧
        walk Point.z (base D 0) path ≤ span D gs + 2*B) ↔ total gs fee ≤ B := by
  constructor
  · rintro ⟨_,ok,ends,hits,cap⟩
    exact (budget depth (aligned_distinct depth order) ok ends hits cap).2
  · intro bound
    refine ⟨_,route_trace depth 0 gs,?_,route_hits order,?_⟩
    · rw [Endpoints,route_finish]; simp [base]
    · rw [route_cost depth,price]
      omega

/-! Two finite variation estimates for straightening room pieces. -/

theorem clip_split (f : P → Int) (h : Int) (x : P) (xs : List P) :
    walk f x xs = walk (fun v => max h (f v)) x xs + walk (fun v => min h (f v)) x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [walk,walk,walk,ih]
    unfold gap
    omega

/-- Raising the bottom to h pays for two inserted endpoint segments
    whenever the piece reached h. Applies also to -z for lowering a top. -/
theorem clamp_cost (f : P → Int) (h : Int) (x : P) (xs : List P)
    (touch : ∃ y ∈ xs, h ≤ f y) :
    gap (f x) (max h (f x)) + walk (fun v => max h (f v)) x xs +
      gap (max h (f (finish x xs))) (f (finish x xs)) ≤ walk f x xs := by
  obtain ⟨y,hy,hit⟩ := touch
  have both := via (x := x) (fun v => min h (f v)) hy
  rw [clip_split f h]
  dsimp only at both
  unfold gap at both ⊢
  omega

/-- On a sample list e of required nonnegative heights the profile
    uses the lesser of its running and remaining maxima. A zero at
    the end is included in the output. -/
def peak : List Int → Int
  | [] => 0
  | x::xs => max x (peak xs)

def profile : Int → List Int → List Int
  | _, [] => [0]
  | prior, x::xs =>
      min (max prior x) (peak (x::xs)) :: profile (max prior x) xs

theorem peak_nonneg (xs : List Int) : 0 ≤ peak xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => rw [peak]; omega

theorem profile_at (prior : Int) (left : List Int) (x : Int) (right : List Int) :
    ∃ a b y, profile prior (left ++ (x::right)) = a ++ (y::b) ∧
      a.length = left.length ∧ x ≤ y ∧ y ≤ peak (left ++ (x::right)) := by
  induction left generalizing prior with
  | nil =>
    refine ⟨[],_,_,rfl,rfl,?_⟩
    simp only [List.nil_append, peak]
    omega
  | cons i left ih =>
    obtain ⟨a,b,y,eq,len,lo,hi⟩ := ih (max prior i)
    rw [List.cons_append,profile,eq]
    exact ⟨_::a,b,y,rfl,by simp [len],lo,by rw [peak]; omega⟩

private theorem profile_walk (xs : List Int) (prior start : Int)
    (matchStart : min start (peak xs) = min prior (peak xs)) :
    walk id start (profile prior xs) = gap start (peak xs) + peak xs := by
  induction xs generalizing prior start with
  | nil => rfl
  | cons x xs ih =>
    rw [profile,walk]
    rw [peak] at matchStart ⊢
    rw [ih _ _ (by omega)]
    unfold gap
    simp only [id_eq]
    omega

theorem profile_cost (xs : List Int) :
    walk id 0 (profile 0 xs) = 2*peak xs := by
  rw [profile_walk xs 0 0 rfl]
  have := peak_nonneg xs
  unfold gap
  omega

/-- The profile cannot cost more than any zero-ended height trace
    that reaches the required heights, even at different times. -/
theorem profile_optimal (required actual : List Int)
    (ends : finish 0 actual = 0)
    (reaches : ∀ x ∈ required, ∃ y ∈ actual, x ≤ y) :
    walk id 0 (profile 0 required) ≤ walk id 0 actual := by
  rw [profile_cost]
  induction required with
  | nil =>
    have low := direct id 0 actual
    simp only [peak,ends,id_eq,gap] at low ⊢
    omega
  | cons x xs ih =>
    obtain ⟨y,hy,xy⟩ := reaches x (by simp)
    have rest := ih (fun z hz => reaches z (by simp [hz]))
    have current := via (x := 0) id hy
    simp only [ends,id_eq,gap] at current
    rw [peak]
    omega

theorem mark_boundaries (drop : NoDrop time prog B) (small : 12*B < D) (depth : 0 < D)
    (mark : Bracketed time prog L D m) :
    (∀ a, time a ≤ time m → prog a < L+D) ∧
    (∀ b, time m ≤ time b → L < prog b) := by
  have h := mark_inside drop small mark
  unfold inside at h
  constructor
  · intro a ha; have := drop a m ha; omega
  · intro b hb; have := drop m b hb; omega

/-- Room and connector cut times need not have a prescribed height.
    The descent between two adjacent sampled chamber peaks must still
    reach the full bottom. -/
theorem mark_price {x y h H : Int} (depth : 0 < D) (pos : 0 ≤ H)
    (lo : -D ≤ x) (hi : x ≤ 0) (left : -D ≤ y) (right : y ≤ 0) (top : H ≤ h) :
    2*D + 2*H ≤ walk id (-D) [x,h,y,-D] := by
  simp only [walk,id_eq,gap]
  omega

theorem progress_le (ok : Trace D p path) :
    walk Point.s p path ≤ walk Point.z p path := by
  have h := simultaneous (gs := []) (by simp [distinct]) ok
  rw [total,Int.add_zero] at h
  exact h

/-- Numerical margin in the proposed construction, with unit chosen
    before denominator clearing. -/
theorem clearance (gs : List Gate) (unit : Int) (pos : 0 < unit)
    (chosen : D = 12*(2*unit + total gs Gate.roof))
    (maxB : B ≤ unit + total gs Gate.roof) : 12*B < D := by omega

/-- End-to-end sampled mark confinement using the vertical cap only. -/
theorem vertical_mark {L : Int} {a m b : Point} (ok : Trace D p path)
    (ends : Endpoints D gs p path)
    (cap : walk Point.z p path ≤ span D gs + 2*B)
    (small : 12*B < D) (lo : band L D a.s) (hi : band L D b.s)
    (prior : [a,m].Sublist (p::path)) (later : [m,b].Sublist (p::path)) :
    inside L D m.s :=
  sampled_mark small (backtracking ends.1 ends.2.2.1 (Int.le_trans (progress_le ok) cap))
    lo hi prior later

end RoofGates
