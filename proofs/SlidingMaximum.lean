prelude
import Init

/-!
Sliding windows for research/spaces/stable_diagrams.md.

For each of two functions take the maximum on the same advancing
windows, then subtract. The variation of the result is at most that
of the original difference. No endpoint agreement is needed for the
inequality. In particular the final samples need not be global maxima.

The finite-partition result uses abstract ordered time, values, and
lengths. It requires attainment of each sampled maximum. A sweep of
n+1 windows has a source witness with n+2 ordered samples, allowing
repetitions. The finite-sequence corollary constructs the maxima and
bounds the witness by the full sum of absolute differences. The last
section supplies ordinary integer data as a concrete instance.

No completeness, continuity of a deformation or solid geometry is
assumed or proved.
-/

namespace SlidingMaximum

class Ordered (X : Type) [LE X] where
  total : ∀ x y : X, x ≤ y ∨ y ≤ x
  trans : ∀ {x y z : X}, x ≤ y → y ≤ z → x ≤ z
  anti : ∀ {x y : X}, x ≤ y → y ≤ x → x = y

variable {T D L : Type} [LE T] [Ordered T] [LE D] [Ordered D] [Sub D]
    [LE L] [Add L] [OfNat L 0]

theorem refl {X : Type} [LE X] [Ordered X] (x : X) : x ≤ x :=
  (Ordered.total x x).elim id id

/-- The distance is additive on ordered intervals, as for absolute
    value. Only the indicated order property of subtraction is used. -/
structure Gauge (D L : Type) [LE D] [Sub D] [LE L] [Add L] [OfNat L 0] where
  sub_le : ∀ {x y a b : D}, x ≤ a → b ≤ y → x - y ≤ a - b
  dist : D → D → L
  symm : ∀ a b, dist a b = dist b a
  same : ∀ a, dist a a = 0
  triangle : ∀ a b c, dist a c ≤ dist a b + dist b c
  segment : ∀ {a b c}, a ≤ b → b ≤ c → dist a b + dist b c = dist a c
  trans : ∀ {x y z : L}, x ≤ y → y ≤ z → x ≤ z
  refl : ∀ a : L, a ≤ a
  zero : ∀ a : L, 0 ≤ a
  mono : ∀ {x y a b : L}, x ≤ a → y ≤ b → x+y ≤ a+b
  assoc : ∀ x y z : L, x+y+z = x+(y+z)
  comm : ∀ x y : L, x+y = y+x
  add_zero : ∀ x : L, x+0 = x

structure Window (T D : Type) where
  left : T
  right : T
  topF : D
  topG : D

namespace Window

variable (w v : Window T D)

def value := w.topF - w.topG
def has (t : T) := w.left ≤ t ∧ t ≤ w.right
def advances := w.left ≤ v.left ∧ w.right ≤ v.right

structure Peak (f : T → D) (m : D) (t : T) : Prop where
  inside : w.has t
  attains : f t = m
  upper : ∀ s, w.has s → f s ≤ m

def Ready (f g : T → D) :=
  (∃ p, w.Peak f w.topF p) ∧ (∃ q, w.Peak g w.topG q)

variable {w v}

omit [Ordered D] [LE D] [Sub D] in
theorem overlap {s t : T} (a : w.advances v) (old : w.has s) (new : v.has t)
    (back : t ≤ s) : w.has t ∧ v.has s :=
  ⟨⟨Ordered.trans a.1 new.1,Ordered.trans back old.2⟩,
   ⟨Ordered.trans new.1 back,Ordered.trans old.2 a.2⟩⟩

/- Ties can be resolved while advancing, without choosing a rightmost
    maximizer or assuming unique maximizers. -/
omit [Sub D] in
theorem later {f : T → D} {x y : D} {p : T}
    (a : w.advances v) (old : w.Peak f x p) (new : ∃ q, v.Peak f y q) :
    ∃ q, p ≤ q ∧ v.Peak f y q := by
  obtain ⟨q,h⟩ := new
  rcases Ordered.total p q with forward | back
  · exact ⟨q,forward,h⟩
  obtain ⟨oldQ,newP⟩ := overlap a old.inside h.inside back
  have small := old.upper _ oldQ
  rw [h.attains,← old.attains] at small
  exact ⟨p,refl _,newP,Ordered.anti (h.upper _ newP) small,h.upper⟩

end Window

namespace Gauge

variable (M : Gauge D L)
variable {f g : T → D} {w v : Window T D} {p q : T}

def diff (f g : T → D) := fun t => f t - g t

section Geometry
include M

omit [Ordered T] in
theorem above (h : w.Peak f w.topF p) (k : w.Peak g w.topG q) :
    w.value ≤ diff f g p :=
  M.sub_le (by rw [h.attains]; exact SlidingMaximum.refl _) (k.upper p h.inside)

omit [Ordered T] in
theorem below (h : w.Peak f w.topF p) (k : w.Peak g w.topG q) :
    diff f g q ≤ w.value :=
  M.sub_le (h.upper q k.inside) (by rw [k.attains]; exact SlidingMaximum.refl _)

/- At a strict rise the old g witness precedes the new f witness. -/
omit [Ordered D] in
theorem rise {r : T} (a : w.advances v) (old : w.Peak g w.topG q) (new : v.Peak f v.topF r)
    (oldF : ∀ s, w.has s → f s ≤ w.topF) (newG : ∀ s, v.has s → g s ≤ v.topG)
    (up : ¬ v.value ≤ w.value) : q ≤ r := by
  rcases Ordered.total q r with yes | no
  · exact yes
  obtain ⟨oldR,newQ⟩ := Window.overlap a old.inside new.inside no
  have left := oldF _ oldR
  have right := newG _ newQ
  rw [old.attains] at right
  rw [new.attains] at left
  exact False.elim (up (M.sub_le left right))

/- At a strict fall the old f witness precedes the new g witness. -/
omit [Ordered D] in
theorem fall {r : T} (a : w.advances v) (old : w.Peak f w.topF p) (new : v.Peak g v.topG r)
    (oldG : ∀ s, w.has s → g s ≤ w.topG) (newF : ∀ s, v.has s → f s ≤ v.topF)
    (down : ¬ w.value ≤ v.value) : p ≤ r := by
  rcases Ordered.total p r with yes | no
  · exact yes
  obtain ⟨oldR,newP⟩ := Window.overlap a old.inside new.inside no
  have left := newF _ newP
  have right := oldG _ oldR
  rw [old.attains] at left
  rw [new.attains] at right
  exact False.elim (down (M.sub_le left right))

end Geometry

/-- A nondecreasing sample of the source. The index n counts increments. -/
inductive Path (h : T → D) : Nat → T → L → Prop where
  | start (t : T) : Path h 0 t 0
  | step {n : Nat} {t s : T} {a : L} :
      Path h n t a → t ≤ s → Path h (n+1) s (a + M.dist (h t) (h s))

/-- A nondecreasing sequence of windows, carrying the variation of the
    successive differences of maxima. -/
inductive Sweep (f g : T → D) : Nat → Window T D → L → Prop where
  | start {w} : Window.Ready w f g → Sweep f g 0 w 0
  | step {n : Nat} {w v : Window T D} {a : L} :
      Sweep f g n w a → w.advances v → v.Ready f g →
      Sweep f g (n+1) v (a + M.dist w.value v.value)

/-- A partial comparison. A witness ends at time p and can charge
    the remaining gap from h(p) to the current output y. -/
def Credit (h : T → D) (n : Nat) (p : T) (a : L) (y : D) :=
  ∃ b, M.Path h n p b ∧ a ≤ b + M.dist (h p) y

variable {h : T → D} {a : L} {n : Nat}

omit [Ordered D] in
theorem reverse_segment {x y z : D} (a : y ≤ x) (b : z ≤ y) :
    M.dist x y + M.dist y z = M.dist x z := by
  rw [M.symm x y,M.symm y z,M.comm,M.segment b a,M.symm]

omit [Ordered T] [Ordered D] in
theorem transfer {y z : D} (credit : M.Credit h n p a y) (next : p ≤ q)
    (segment : M.dist (h p) y + M.dist y z = M.dist (h p) z) :
    M.Credit h (n+1) q (a + M.dist y z) z := by
  obtain ⟨b,path,le⟩ := credit
  refine ⟨_,.step path next,?_⟩
  have bound := M.mono le (M.refl (M.dist y z))
  rw [M.assoc,segment] at bound
  rw [M.assoc]
  exact M.trans bound (M.mono (M.refl _) (M.triangle _ _ _))

omit [Ordered T] [Ordered D] in
theorem close {y : D} (credit : M.Credit h n p a y) (next : p ≤ q)
    (middle : M.dist (h p) y + M.dist y (h q) = M.dist (h p) (h q)) :
    ∃ b, M.Path h (n+1) q b ∧ a ≤ b := by
  obtain ⟨b,path,le⟩ := credit
  refine ⟨_,.step path next,?_⟩
  have range := M.mono (M.refl (M.dist (h p) y)) (M.zero (M.dist y (h q)))
  rw [M.add_zero,middle] at range
  exact M.trans le (M.mono (M.refl _) range)

/-- A separate source sample is available for each extremizer.
    A rise extends the old g sample to either new extremizer. A fall
    extends the old f sample. At equal values each can advance alone. -/
theorem credits (sweep : M.Sweep f g n w a) :
    (∃ p, w.Peak f w.topF p ∧ M.Credit (diff f g) n p a w.value) ∧
    (∃ q, w.Peak g w.topG q ∧ M.Credit (diff f g) n q a w.value) := by
  induction sweep with
  | @start w ready =>
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := ready
    exact ⟨⟨p,hp,_,.start p,M.zero _⟩,⟨q,hq,_,.start q,M.zero _⟩⟩
  | @step n w v a _ advance ready ih =>
    obtain ⟨⟨p,hp,cp⟩,⟨q,hq,cq⟩⟩ := ih
    obtain ⟨r,pr,hr⟩ := Window.later advance hp ready.1
    obtain ⟨s,qs,hs⟩ := Window.later advance hq ready.2
    refine ⟨⟨r,hr,?_⟩,⟨s,hs,?_⟩⟩
    · by_cases down : v.value ≤ w.value
      · exact M.transfer cp pr (M.reverse_segment (M.above hp hq) down)
      have up := (Ordered.total v.value w.value).resolve_left down
      exact M.transfer cq (M.rise advance hq hr hp.upper hs.upper down)
        (M.segment (M.below hp hq) up)
    by_cases up : w.value ≤ v.value
    · exact M.transfer cq qs (M.segment (M.below hp hq) up)
    have down := (Ordered.total w.value v.value).resolve_left up
    exact M.transfer cp (M.fall advance hp hs hq.upper hr.upper up)
      (M.reverse_segment (M.above hp hq) down)

/-- Finite-partition comparison. No condition at either endpoint. -/
theorem partition (sweep : M.Sweep f g n w a) :
    ∃ t b, w.has t ∧ M.Path (diff f g) (n+1) t b ∧ a ≤ b := by
  obtain ⟨⟨p,hp,cp⟩,⟨q,hq,cq⟩⟩ := M.credits sweep
  rcases Ordered.total p q with pq | qp
  · obtain ⟨b,path,le⟩ := M.close cp pq
      (M.reverse_segment (M.above hp hq) (M.below hp hq))
    exact ⟨q,b,hq.inside,path,le⟩
  obtain ⟨b,path,le⟩ := M.close cq qp (M.segment (M.below hp hq) (M.above hp hq))
  exact ⟨p,b,hp.inside,path,le⟩

/-- Consequently every bound on all finite source partitions is also
    a bound on all finite output partitions. This formulation does not
    require a supremum in the length type. -/
theorem variation_bound (limit : L)
    (cap : ∀ i t b, M.Path (diff f g) i t b → b ≤ limit)
    (sweep : M.Sweep f g n w a) : a ≤ limit := by
  obtain ⟨t,b,_,path,le⟩ := M.partition sweep
  exact M.trans le (cap _ t b path)

/-- Variation bounds on an arbitrary ordered domain use all finite
    nondecreasing samples, with both endpoints free. -/
def Bound {X : Type} [LE X] (h : X → D) (limit : L) :=
  ∀ i t b, M.Path h i t b → b ≤ limit

def IsVariation {X : Type} [LE X] (h : X → D) (v : L) :=
  M.Bound h v ∧ ∀ u, M.Bound h u → v ≤ u

variable {X : Type} [LE X]

omit [Ordered T] [Ordered D] in
theorem sampled_path (windows : X → Window T D) (ok : ∀ x, (windows x).Ready f g)
    (advance : ∀ x y, x ≤ y → (windows x).advances (windows y))
    {x : X} (path : M.Path (fun i => (windows i).value) n x a) :
    M.Sweep f g n (windows x) a := by
  induction path with
  | start t => exact .start (ok t)
  | step _ le ih => exact .step ih (advance _ _ le) (ok _)

theorem all_partitions (windows : X → Window T D) (ok : ∀ x, (windows x).Ready f g)
    (advance : ∀ x y, x ≤ y → (windows x).advances (windows y))
    {limit : L} (source : M.Bound (diff f g) limit) :
    M.Bound (fun x => (windows x).value) limit :=
  fun _ _ _ path => M.variation_bound limit source (M.sampled_path windows ok advance path)

/-- Least upper bounds compare whenever they exist. This form does
    not require a concrete maximum search or any finite time grid. -/
theorem total_variation (windows : X → Window T D) (ok : ∀ x, (windows x).Ready f g)
    (advance : ∀ x y, x ≤ y → (windows x).advances (windows y))
    {input output : L} (source : M.IsVariation (diff f g) input)
    (target : M.IsVariation (fun x => (windows x).value) output) : output ≤ input :=
  target.2 input (M.all_partitions windows ok advance source.1)

/-- Full variation of the n+1 consecutive samples 0,...,n. -/
def tv (h : Nat → D) : Nat → L
  | 0 => 0
  | n+1 => tv h n + M.dist (h n) (h (n+1))

omit [Ordered T] [Ordered D] in
theorem sample (f g : T → D) (w : Nat → Window T D) (n : Nat)
    (ready : ∀ i, i ≤ n → (w i).Ready f g)
    (advance : ∀ i, i < n → (w i).advances (w (i+1))) :
    M.Sweep f g n (w n) (M.tv (fun i => (w i).value) n) := by
  induction n with
  | zero => exact .start (ready 0 (Nat.le_refl _))
  | succ n ih =>
    exact .step (ih (fun i le => ready i (by omega)) (fun i lt => advance i (by omega)))
      (advance n (by omega)) (ready _ (Nat.le_refl _))

omit [Ordered D] in
theorem interval (h : Nat → D) {i j : Nat} (le : i ≤ j) :
    M.tv h i + M.dist (h i) (h j) ≤ M.tv h j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    rw [eq,M.same,M.add_zero]
    exact M.refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq,M.same,M.add_zero]
      exact M.refl _
    apply M.trans (M.mono (M.refl _) (M.triangle _ (h j) _))
    rw [← M.assoc]
    exact M.mono (ih (by omega)) (M.refl _)

omit [Ordered D] in
theorem tv_mono (h : Nat → D) {i j : Nat} (le : i ≤ j) :
    M.tv h i ≤ M.tv h j := by
  have lower := M.mono (M.refl (M.tv h i)) (M.zero (M.dist (h i) (h j)))
  rw [M.add_zero] at lower
  exact M.trans lower (M.interval h le)

omit [Ordered D] in
theorem path_le {h : Nat → D} {n t : Nat} {a : L} (path : M.Path h n t a) :
    a ≤ M.tv h t := by
  induction path with
  | start => exact M.zero _
  | step _ le ih =>
    exact M.trans (M.mono ih (M.refl _)) (M.interval h le)

instance : Ordered Nat where
  total := Nat.le_total
  trans := Nat.le_trans
  anti := Nat.le_antisymm

theorem finite (f g : Nat → D) (w : Nat → Window Nat D) (n N : Nat)
    (ready : ∀ i, i ≤ n → (w i).Ready f g)
    (advance : ∀ i, i < n → (w i).advances (w (i+1)))
    (last : (w n).right ≤ N) :
    M.tv (fun i => (w i).value) n ≤ M.tv (diff f g) N := by
  obtain ⟨_,_,inside,path,le⟩ := M.partition (M.sample f g w n ready advance)
  exact M.trans le (M.trans (M.path_le path) (M.tv_mono _ (Nat.le_trans inside.2 last)))

end Gauge

section Operator

variable [DecidableRel ((· ≤ ·) : D → D → Prop)]

/-- Maximum over the n+1 samples beginning at i. -/
def scan (f : Nat → D) (i : Nat) : Nat → D
  | 0 => f i
  | n+1 =>
    let x := scan f i n
    if x ≤ f (i+n+1) then f (i+n+1) else x

def top (f : Nat → D) (i j : Nat) := scan f i (j-i)

def rolling (f : Nat → D) (a i : Nat) := top f (i-a) i

omit [Sub D] in
theorem scan_spec (f : Nat → D) (i n : Nat) :
    (∃ t, i ≤ t ∧ t ≤ i+n ∧ f t = scan f i n) ∧
    ∀ t, i ≤ t → t ≤ i+n → f t ≤ scan f i n := by
  induction n with
  | zero =>
    refine ⟨⟨i,Nat.le_refl _,Nat.le_refl _,rfl⟩,?_⟩
    intro t lo hi
    rw [show t = i by omega]
    exact refl _
  | succ n ih =>
    obtain ⟨⟨p,lo,hi,eq⟩,cap⟩ := ih
    rw [scan]
    split
    · next inc =>
      refine ⟨⟨i+n+1,by omega,by omega,rfl⟩,?_⟩
      intro t a b
      by_cases last : t = i+n+1
      · rw [last]; exact refl _
      exact Ordered.trans (cap t a (by omega)) inc
    next back =>
      refine ⟨⟨p,lo,by omega,eq⟩,?_⟩
      intro t a b
      by_cases last : t = i+n+1
      · rw [last]
        exact (Ordered.total _ _).resolve_right back
      exact cap t a (by omega)

omit [Sub D] in
theorem top_spec (f : Nat → D) {i j : Nat} (le : i ≤ j) :
    (∃ t, i ≤ t ∧ t ≤ j ∧ f t = top f i j) ∧
    ∀ t, i ≤ t → t ≤ j → f t ≤ top f i j := by
  have h := scan_spec f i (j-i)
  rw [Nat.add_sub_of_le le] at h
  exact h

def observe (f g : Nat → D) (i j : Nat) : Window Nat D :=
  ⟨i,j,top f i j,top g i j⟩

omit [Sub D] in
theorem ready (f g : Nat → D) {i j : Nat} (le : i ≤ j) : (observe f g i j).Ready f g := by
  obtain ⟨⟨p,lp,hp,ep⟩,fp⟩ := top_spec f le
  obtain ⟨⟨q,lq,hq,eq⟩,gq⟩ := top_spec g le
  exact ⟨⟨p,⟨lp,hp⟩,ep,fun x hx => fp x hx.1 hx.2⟩,
    ⟨q,⟨lq,hq⟩,eq,fun x hx => gq x hx.1 hx.2⟩⟩

variable (M : Gauge D L)

theorem advancing (f g : Nat → D) (left right : Nat → Nat) (n N : Nat)
    (ok : ∀ i, i ≤ n → left i ≤ right i)
    (lo : ∀ i, i < n → left i ≤ left (i+1))
    (hi : ∀ i, i < n → right i ≤ right (i+1)) (last : right n ≤ N) :
    M.tv (fun i => top f (left i) (right i) - top g (left i) (right i)) n ≤
      M.tv (fun i => f i - g i) N :=
  M.finite f g (fun i => observe f g (left i) (right i)) n N
    (fun i h => ready f g (ok i h)) (fun i h => ⟨lo i h,hi i h⟩) last

theorem sliding (f g : Nat → D) (a n : Nat) :
    M.tv (fun i => rolling f a i - rolling g a i) n ≤ M.tv (fun i => f i - g i) n :=
  advancing M f g (fun i => i-a) id n n
    (fun i _ => Nat.sub_le i a) (fun i _ => Nat.sub_le_sub_right (Nat.le_succ i) a)
    (fun i _ => Nat.le_succ i) (Nat.le_refl _)

section OrderProperties

omit [Sub D]

theorem rolling_spec (f : Nat → D) (a i : Nat) :
    (∃ t, i-a ≤ t ∧ t ≤ i ∧ f t = rolling f a i) ∧
    ∀ t, i-a ≤ t → t ≤ i → f t ≤ rolling f a i :=
  top_spec f (Nat.sub_le i a)

omit [Ordered D] in
theorem identity (f : Nat → D) : rolling f 0 = f := by
  funext i
  simp [rolling,top,scan]

omit [Ordered D] in
theorem initial (f : Nat → D) (a : Nat) : rolling f a 0 = f 0 := by simp [rolling,top,scan]

theorem terminal (f : Nat → D) (a n : Nat) (high : ∀ t, t ≤ n → f t ≤ f n) :
    rolling f a n = f n := by
  obtain ⟨⟨p,_,hi,eq⟩,cap⟩ := rolling_spec f a n
  apply Ordered.anti
  · rw [← eq]; exact high p hi
  exact cap n (Nat.sub_le _ _) (Nat.le_refl _)

theorem monotone {f g : Nat → D} (le : ∀ i, f i ≤ g i) (a i : Nat) :
    rolling f a i ≤ rolling g a i := by
  obtain ⟨⟨p,lo,hi,eq⟩,_⟩ := rolling_spec f a i
  rw [← eq]
  exact Ordered.trans (le p) ((rolling_spec g a i).2 p lo hi)

theorem commute (m : D → D) (mono : ∀ x y, x ≤ y → m x ≤ m y)
    (f : Nat → D) (a i : Nat) : rolling (fun t => m (f t)) a i = m (rolling f a i) := by
  obtain ⟨⟨p,lo,hi,eq⟩,cap⟩ := rolling_spec f a i
  obtain ⟨⟨q,lq,hq,eq'⟩,top⟩ := rolling_spec (fun t => m (f t)) a i
  apply Ordered.anti
  · rw [← eq']; exact mono _ _ (cap q lq hq)
  rw [← eq]
  exact top p lo hi

/-- Preservation of nondecreasing lower and upper walls. -/
theorem corridor (y z : Nat → D) (low high : D → D)
    (l : ∀ x x', x ≤ x' → low x ≤ low x')
    (u : ∀ x x', x ≤ x' → high x ≤ high x')
    (inside : ∀ i, low (z i) ≤ y i ∧ y i ≤ high (z i)) (a i : Nat) :
    low (rolling z a i) ≤ rolling y a i ∧ rolling y a i ≤ high (rolling z a i) := by
  rw [← commute low l,← commute high u]
  exact ⟨monotone (fun t => (inside t).1) a i,monotone (fun t => (inside t).2) a i⟩

/-- Composing two trailing maxima adds their window lengths. -/
theorem compose (f : Nat → D) (a b : Nat) :
    rolling (rolling f a) b = rolling f (a+b) := by
  funext i
  obtain ⟨⟨p,lp,hp,ep⟩,cap⟩ := rolling_spec (rolling f a) b i
  obtain ⟨⟨q,lq,hq,eq⟩,bound⟩ := rolling_spec f (a+b) i
  apply Ordered.anti
  · obtain ⟨⟨r,lr,hr,er⟩,_⟩ := rolling_spec f a p
    rw [← ep,← er]
    exact bound r (by omega) (by omega)
  let j := max (i-b) q
  rw [← eq]
  exact Ordered.trans ((rolling_spec f a j).2 q (by omega) (by omega))
    (cap j (by omega) (by omega))

theorem sorted (f : Nat → D) {a n : Nat} (wide : n ≤ a) {i j : Nat}
    (ij : i ≤ j) (last : j ≤ n) : rolling f a i ≤ rolling f a j := by
  obtain ⟨⟨p,_,hp,ep⟩,_⟩ := rolling_spec f a i
  rw [← ep]
  exact (rolling_spec f a j).2 p (by omega) (by omega)

end OrderProperties

theorem projected (y z : Nat → D) (m : D → D)
    (mono : ∀ x x', x ≤ x' → m x ≤ m x') (a n : Nat) :
    M.tv (fun i => rolling y a i - m (rolling z a i)) n ≤
      M.tv (fun i => y i - m (z i)) n := by
  have le := sliding M y (fun i => m (z i)) a n
  simp only [commute m mono] at le
  exact le

/-- Increasing window width cannot increase the variation, even
    relative to an already smoothed pair of functions. -/
theorem wider (f g : Nat → D) {a b : Nat} (le : a ≤ b) (n : Nat) :
    M.tv (fun i => rolling f b i - rolling g b i) n ≤
      M.tv (fun i => rolling f a i - rolling g a i) n := by
  have h := sliding M (rolling f a) (rolling g a) (b-a) n
  rw [compose,compose,Nat.add_sub_of_le le] at h
  exact h

end Operator

instance : Ordered Int where
  total := Int.le_total
  trans := Int.le_trans
  anti := Int.le_antisymm

/-- Ordinary absolute differences, with arbitrary signed integer samples. -/
def integer : Gauge Int Nat where
  sub_le := by intros; omega
  dist := fun a b => (a-b).natAbs
  symm := by intros; dsimp only; omega
  same := by intros; dsimp only; omega
  triangle := by intros; dsimp only; omega
  segment := by intros; dsimp only; omega
  trans := Nat.le_trans
  refl := Nat.le_refl
  zero := Nat.zero_le
  mono := Nat.add_le_add
  assoc := Nat.add_assoc
  comm := Nat.add_comm
  add_zero := Nat.add_zero

theorem integer_tv (f g : Nat → Int) (a n : Nat) :
    integer.tv (fun i => rolling f a i - rolling g a i) n ≤
      integer.tv (fun i => f i - g i) n :=
  sliding integer f g a n

theorem integer_projection (y z : Nat → Int) (scale : Int) (pos : 0 ≤ scale) (a n : Nat) :
    integer.tv (fun i => rolling y a i - scale * rolling z a i) n ≤
      integer.tv (fun i => y i - scale * z i) n :=
  projected integer y z (fun x => scale*x) (fun _ _ h => Int.mul_le_mul_of_nonneg_left h pos) a n

end SlidingMaximum
